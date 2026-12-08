import os
import sys
import time
from datetime import datetime, time as dtime
from collections import deque
from zoneinfo import ZoneInfo
import requests

TZ = ZoneInfo("Asia/Taipei")

# === 核心參數設定 ===
DEFAULT_WATCHLIST = "tse_2344.tw,tse_2303.tw,tse_2409.tw,tse_3037.tw"
# 啟動通知用對照表（盤中收到 MIS 報價後也會自動以即時股名更新）
STOCK_NAMES = {
    "2330": "台積電",
    "2303": "聯電",
    "2344": "華邦電",
    "2409": "友達",
    "3037": "欣興",
    "3481": "群創",
    "6271": "同欣電",
}

POLL_SEC = 5
STALE_SEC = 90
START_TIME = dtime(9, 0)
END_TIME = dtime(13, 25)
HOLIDAY_GRACE = dtime(9, 10)
NODATA_WAIT_SEC = 120

# 風控與訊號參數
DAILY_MAX_LOSS = 1500
FEE_TAX_RATE = 0.0025      # 手續費(約3.5折) + 當沖證交稅(0.15%) ≈ 0.25%
VOL_SURGE_RATIO = 1.5      # 1分K出量門檻：大於前3根均量 1.5 倍
COOLDOWN_SEC = 600         # 同股同訊號冷卻 10 分鐘
EMPTY_RESET_LIMIT = 6      # 連續 6 次空資料主動重取 MIS Cookie


def extract_code(ex_ch: str) -> str:
    """將 tse_2344.tw 或 otc_8069.tw 轉為純數字代號 2344 / 8069"""
    s = ex_ch.strip()
    if "_" in s:
        s = s.split("_", 1)[1]
    if "." in s:
        s = s.split(".", 1)[0]
    return s


def get_webhook_url() -> str:
    url = (os.getenv("DISCORD_WEBHOOK") or os.getenv("DISCORD_WEBHOOK_URL") or "").strip()
    if url and not url.startswith("https://discord.com/api/webhooks/"):
        print("[WARN] Webhook URL 格式異常，略過推播")
        return ""
    return url


def post_discord(content: str) -> None:
    url = get_webhook_url()
    if not url:
        print(f"[DRY-RUN]\n{content}\n{'-'*40}")
        return
    payload = {"content": content[:1900], "allowed_mentions": {"parse": []}}
    for _ in range(3):
        try:
            r = requests.post(url, json=payload, timeout=10)
            if r.status_code == 429:
                wait = float(r.json().get("retry_after", 2))
                time.sleep(min(wait, 10))
                continue
            r.raise_for_status()
            return
        except Exception as e:
            print(f"[ERROR] Discord 推播失敗: {e}")
            time.sleep(2)


def calc_risk_plan(price: float) -> tuple[int, int, float]:
    """依單日 -1,500 元紅線反推建議張數、單筆停損預算與硬停損價"""
    if price >= 80:
        lots, budget = 1, DAILY_MAX_LOSS          # 百元級距：1槍制 (-1,500)
    elif price >= 40:
        lots, budget = 1, DAILY_MAX_LOSS // 2     # 中價位：2槍制 (-750)
    else:
        lots, budget = 2, DAILY_MAX_LOSS // 2     # 低價位：2槍制 (-750)

    notional = price * 1000 * lots
    cost = notional * FEE_TAX_RATE
    max_price_drop = max((budget - cost) / (1000 * lots), 0.05)
    stop_price = round(price - max_price_drop, 2)
    return lots, budget, stop_price


class StockTracker:
    def __init__(self, ex_ch: str):
        self.ex_ch = ex_ch
        self.code = extract_code(ex_ch)
        self.name = STOCK_NAMES.get(self.code, "")
        self.prev_cum_vol = None
        self.vwap_pv = 0.0
        self.vwap_v = 0.0

        # 1分K與5分K狀態
        self.cur_1m = None
        self.bars_1m = deque(maxlen=60)
        self.cur_5m = None
        self.bars_5m = deque(maxlen=60)

        self.in_alert_watch = False
        self.last_alert_ts = {"ENTRY": 0.0, "EXIT": 0.0}

    @property
    def display_name(self) -> str:
        return f"{self.code} {self.name}".strip()

    @property
    def vwap(self) -> float:
        return self.vwap_pv / self.vwap_v if self.vwap_v > 0 else 0.0

    def update(self, name: str, price: float, cum_vol: int, ts: datetime) -> list[str]:
        if name and name != self.ex_ch:
            self.name = name.strip()
        alerts = []

        # 計算增量成交量（張）
        if self.prev_cum_vol is None:
            delta_vol = 0
        else:
            delta_vol = max(cum_vol - self.prev_cum_vol, 0)
        self.prev_cum_vol = cum_vol

        if delta_vol > 0:
            self.vwap_pv += price * delta_vol
            self.vwap_v += delta_vol

        # --- 1分K 聚合 ---
        m1_key = ts.strftime("%H:%M")
        if self.cur_1m is None:
            self.cur_1m = {"k": m1_key, "o": price, "h": price, "l": price, "c": price, "v": delta_vol}
        elif self.cur_1m["k"] != m1_key:
            closed_1m = self.cur_1m
            self.bars_1m.append(closed_1m)
            self.cur_1m = {"k": m1_key, "o": price, "h": price, "l": price, "c": price, "v": delta_vol}
            msg = self._check_1m_entry(closed_1m, ts)
            if msg:
                alerts.append(msg)
        else:
            self.cur_1m["h"] = max(self.cur_1m["h"], price)
            self.cur_1m["l"] = min(self.cur_1m["l"], price)
            self.cur_1m["c"] = price
            self.cur_1m["v"] += delta_vol

        # --- 5分K 聚合 ---
        m5_bucket = (ts.minute // 5) * 5
        m5_key = f"{ts.hour:02d}:{m5_bucket:02d}"
        if self.cur_5m is None:
            self.cur_5m = {"k": m5_key, "o": price, "h": price, "l": price, "c": price, "v": delta_vol}
        elif self.cur_5m["k"] != m5_key:
            closed_5m = self.cur_5m
            self.bars_5m.append(closed_5m)
            self.cur_5m = {"k": m5_key, "o": price, "h": price, "l": price, "c": price, "v": delta_vol}
            msg = self._check_5m_exit(closed_5m, ts)
            if msg:
                alerts.append(msg)
        else:
            self.cur_5m["h"] = max(self.cur_5m["h"], price)
            self.cur_5m["l"] = min(self.cur_5m["l"], price)
            self.cur_5m["c"] = price
            self.cur_5m["v"] += delta_vol

        return alerts

    def _ma(self, bars: deque, n: int) -> float | None:
        if len(bars) < n:
            return None
        return sum(b["c"] for b in list(bars)[-n:]) / n

    def _is_5m_bullish(self, price: float) -> bool:
        if self.vwap <= 0 or price < self.vwap:
            return False
        ma20 = self._ma(self.bars_5m, 20)
        if ma20 is not None:
            return price >= ma20
        ma5 = self._ma(self.bars_5m, 5)
        return ma5 is not None and price >= ma5

    def _check_1m_entry(self, bar: dict, ts: datetime) -> str | None:
        now_ts = ts.timestamp()
        if now_ts - self.last_alert_ts["ENTRY"] < COOLDOWN_SEC:
            return None
        if len(self.bars_1m) < 5:
            return None

        c, o, l, v = bar["c"], bar["o"], bar["l"], bar["v"]
        if not self._is_5m_bullish(c):
            return None

        prev3 = list(self.bars_1m)[-4:-1]
        avg_v3 = sum(b["v"] for b in prev3) / 3
        if not (c > o and avg_v3 > 0 and v >= avg_v3 * VOL_SURGE_RATIO):
            return None

        ma_ref = self._ma(self.bars_5m, 5) or self._ma(self.bars_1m, 20)
        if ma_ref is None or abs(l - ma_ref) / ma_ref > 0.005:
            return None

        lots, budget, stop_price = calc_risk_plan(c)
        self.in_alert_watch = True
        self.last_alert_ts["ENTRY"] = now_ts

        return (
            f"🟢 **【當沖多方轉強訊號】{self.display_name}**\n"
            f"⏰ 時間：{ts.strftime('%H:%M')} | 現價：**{c}** | VWAP：{self.vwap:.2f}\n"
            f"📊 訊號：5分K站穩多方 ＋ 1分K回測支撐出量轉強（量比 {v/avg_v3:.1f}x）\n"
            f"🛡️ 風控紅線（單日上限 -{DAILY_MAX_LOSS}）：建議上限 **{lots} 張**｜單筆預算 -{budget}｜硬停損參考 **{stop_price}**\n"
            f"📌 紀律提醒：成交 30 秒內掛觸價停損，獲利後切回 **5分K** 守 5MA，勿看 1分K 亂跑！"
        )

    def _check_5m_exit(self, bar: dict, ts: datetime) -> str | None:
        if not self.in_alert_watch:
            return None
        now_ts = ts.timestamp()
        if now_ts - self.last_alert_ts["EXIT"] < COOLDOWN_SEC:
            return None

        ma5 = self._ma(self.bars_5m, 5)
        if ma5 is None:
            return None

        if bar["c"] < ma5:
            self.in_alert_watch = False
            self.last_alert_ts["EXIT"] = now_ts
            return (
                f"🔴 **【5分K 移動停利／轉弱警示】{self.display_name}**\n"
                f"⏰ 時間：{ts.strftime('%H:%M')} | 5分K收盤：**{bar['c']}** ＜ 5分K 5MA ({ma5:.2f})\n"
                f"📌 紀律提醒：依守則執行移動停利或檢視平倉，嚴禁凹單！"
            )
        return None


def create_mis_session() -> requests.Session:
    sess = requests.Session()
    sess.headers.update({"User-Agent": "Mozilla/5.0"})
    try:
        sess.get("https://mis.twse.com.tw/stock/index.jsp", timeout=10)
    except Exception as e:
        print(f"[WARN] MIS 首頁暖機失敗: {e}")
    return sess


def fetch_mis(sess: requests.Session, ex_ch_list: list[str]) -> list[dict]:
    url = f"https://mis.twse.com.tw/stock/api/getStockInfo.jsp?ex_ch={'|'.join(ex_ch_list)}&json=1&delay=0"
    r = sess.get(url, timeout=10)
    r.raise_for_status()
    return r.json().get("msgArray", [])


def run_monitor() -> None:
    raw_list = os.getenv("DAYTRADE_WATCHLIST", DEFAULT_WATCHLIST)
    ex_ch_list = [x.strip() for x in raw_list.split(",") if x.strip()]
    trackers = {code: StockTracker(code) for code in ex_ch_list}

    sess = create_mis_session()
    empty_streak = 0
    got_any_data = False
    first_try_ts = None

    watch_display = "、".join(t.display_name for t in trackers.values())
    post_discord(
        f"🔔 **台股當沖盤中監控啟動**\n"
        f"監控標的：{watch_display}\n"
        f"單日風控紅線：**-{DAILY_MAX_LOSS} 元**（百元股限 1 張／50元以下限 2 槍）"
    )

    while True:
        now = datetime.now(TZ)
        if now.time() < START_TIME:
            time.sleep(10)
            continue
        if now.time() >= END_TIME:
            post_discord("🏁 **13:25 收盤試撮前，當沖監控自動結束。** 請確認部位平倉或依計畫留倉。")
            break

        if first_try_ts is None:
            first_try_ts = time.time()

        try:
            rows = fetch_mis(sess, ex_ch_list)
        except Exception as e:
            print(f"[WARN] MIS 請求異常: {e}")
            rows = []

        if not rows:
            empty_streak += 1
            if empty_streak >= EMPTY_RESET_LIMIT:
                print("[INFO] 連續取回空資料，重置 MIS Session 重新取 Cookie")
                sess = create_mis_session()
                empty_streak = 0
            if not got_any_data and now.time() >= HOLIDAY_GRACE and (time.time() - first_try_ts) >= NODATA_WAIT_SEC:
                post_discord("📅 09:10 後仍無有效報價，判定今日台股休市，監控結束。")
                break
            time.sleep(POLL_SEC)
            continue

        empty_streak = 0
        for row in rows:
            z = row.get("z", "-")
            v = row.get("v", "-")
            t_str = row.get("t", "")
            if z == "-" or v == "-" or not t_str:
                continue
            try:
                price = float(z)
                cum_vol = int(v)
                t_dt = datetime.strptime(f"{now.strftime('%Y-%m-%d')} {t_str}", "%Y-%m-%d %H:%M:%S").replace(tzinfo=TZ)
            except ValueError:
                continue

            if abs((now - t_dt).total_seconds()) > STALE_SEC:
                continue

            got_any_data = True
            code = f"{row.get('ex', 'tse')}_{row.get('c', '')}.tw"
            if code in trackers:
                alerts = trackers[code].update(row.get("n", ""), price, cum_vol, t_dt)
                for msg in alerts:
                    post_discord(msg)

        time.sleep(POLL_SEC)


if __name__ == "__main__":
    if "--test" in sys.argv:
        raw_list = os.getenv("DAYTRADE_WATCHLIST", DEFAULT_WATCHLIST)
        watch_display = "、".join(StockTracker(x.strip()).display_name for x in raw_list.split(",") if x.strip())
        lots, budget, stop = calc_risk_plan(100.0)
        post_discord(
            f"✅ **當沖監控測試訊息**\n"
            f"監控標的：{watch_display}\n"
            f"100元標的風控試算 → 上限 {lots} 張｜預算 -{budget}｜硬停損 {stop}"
        )
        sys.exit(0)
    run_monitor()
