import csv
import io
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
HOT_SYNC_SEC = 15          # 每 15 秒檢查一次 Google 試算表 CSV
STALE_SEC = 90
START_TIME = dtime(9, 0)
END_TIME = dtime(13, 25)
HOLIDAY_GRACE = dtime(9, 10)
NODATA_WAIT_SEC = 120

# 風控與訊號參數
DAILY_MAX_LOSS = 1500
FEE_TAX_RATE = 0.0025      # 手續費(約3.5折) + 當沖證交稅(0.15%) ≈ 0.25%
VOL_SURGE_RATIO = 1.5      # 1分K一般出量門檻：前3根均量 1.5 倍
MA_PROXIMITY_PCT = 0.005   # 1分K回測/反彈貼近均線容許誤差：0.5%
HEARTBEAT_SEC = 300        # 每 5 分鐘在 Actions Log 印出一次盤中心跳狀態
VOL_SPIKE_RATIO = 2.0      # 1分K急拉/急殺爆量門檻：前3根均量 2.0 倍
COOLDOWN_SEC = 600         # 同股同訊號冷卻 10 分鐘
EMPTY_RESET_LIMIT = 6      # 連續 6 次空資料主動重取 MIS Cookie


def extract_code(ex_ch: str) -> str:
    s = ex_ch.strip()
    if "_" in s:
        s = s.split("_", 1)[1]
    if "." in s:
        s = s.split(".", 1)[0]
    return s


def normalize_ex_ch(raw_code: str) -> str:
    """將 2344 轉為 tse_2344.tw；上櫃請填 otc_8069.tw"""
    s = str(raw_code or "").strip().lower()
    if not s:
        return ""
    if s.startswith(("tse_", "otc_")):
        return s if s.endswith(".tw") else f"{s}.tw"
    return f"tse_{s}.tw"


def normalize_side(raw_side: str) -> str:
    """將「做多 / 放空 / 做空」（或 long / short）統一轉為 'long' 或 'short'"""
    s = (raw_side or "").strip().lower()
    if s in ("放空", "做空", "空", "空單", "short"):
        return "short"
    return "long"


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


def calc_risk_plan(
    price: float,
    custom_lots: int | None = None,
    side: str = "long",
) -> tuple[int, int, float]:
    """依單日 -1,500 元紅線反推建議張數、單筆停損預算與多空硬停損價"""
    if custom_lots is not None:
        lots = max(custom_lots, 1)
        budget = DAILY_MAX_LOSS if (price * lots >= 80) else DAILY_MAX_LOSS // 2
    else:
        if price >= 80:
            lots, budget = 1, DAILY_MAX_LOSS
        elif price >= 40:
            lots, budget = 1, DAILY_MAX_LOSS // 2
        else:
            lots, budget = 2, DAILY_MAX_LOSS // 2

    notional = price * 1000 * lots
    cost = notional * FEE_TAX_RATE
    max_price_move = max((budget - cost) / (1000 * lots), 0.05)

    if side == "short":
        stop_price = round(price + max_price_move, 2)
    else:
        stop_price = round(price - max_price_move, 2)
    return lots, budget, stop_price


class PositionHotSync:
    """從 Google 試算表公開 CSV 連結熱同步持倉，不中斷盤中 K 棒累積"""

    def __init__(self, csv_url: str, interval_sec: int = HOT_SYNC_SEC):
        self.csv_url = (csv_url or "").strip()
        self.interval_sec = interval_sec
        self.last_sync_ts = 0.0
        self.current_pos: dict | None = None

    @property
    def enabled(self) -> bool:
        return bool(self.csv_url)

    def fetch_now(self) -> tuple[dict | None, bool, str | None]:
        """立即抓取一次 CSV；回傳 (current_pos, changed, error_msg)"""
        if not self.csv_url:
            return self.current_pos, False, None

        now = time.time()
        self.last_sync_ts = now
        try:
            sep = "&" if "?" in self.csv_url else "?"
            url = f"{self.csv_url}{sep}_t={int(now)}"
            resp = requests.get(url, timeout=8)
            resp.raise_for_status()
            resp.encoding = "utf-8-sig"

            rows = list(csv.DictReader(io.StringIO(resp.text)))
            new_pos = None
            if rows:
                row = {str(k).strip().lower(): (v or "").strip() for k, v in rows[0].items() if k}
                code = normalize_ex_ch(row.get("pos_code", ""))
                price_str = row.get("entry_price", "")
                lots_str = row.get("lots", "1")
                if code and price_str:
                    new_pos = {
                        "side": normalize_side(row.get("side", "做多")),
                        "code": code,
                        "entry_price": float(price_str),
                        "lots": max(int(float(lots_str or "1")), 1),
                    }

            changed = (new_pos != self.current_pos)
            self.current_pos = new_pos
            return self.current_pos, changed, None
        except Exception as e:
            return self.current_pos, False, str(e)

    def sync_if_due(self) -> tuple[dict | None, bool]:
        if not self.csv_url:
            return self.current_pos, False
        if (time.time() - self.last_sync_ts) < self.interval_sec:
            return self.current_pos, False
        pos, changed, err = self.fetch_now()
        if err:
            print(f"[HotSync] 讀取試算表失敗（維持原狀態）: {err}")
        return pos, changed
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

        # 持倉監控狀態
        self.pos_side: str | None = None   # "long" 或 "short"
        self.pos_entry: float | None = None
        self.pos_lots: int = 0
        self.pos_budget: int = DAILY_MAX_LOSS
        self.pos_stop_price: float = 0.0
        self.pos_tp1_price: float = 0.0
        self.pos_breakeven: float = 0.0
        self.tp1_notified = False
        self.stop_notified = False

        # 訊號觸發後的 5分K 追蹤狀態（"long" / "short" / None）
        self.watch_side: str | None = None
        self.last_alert_ts = {
            "LONG_ENTRY": 0.0,
            "SHORT_ENTRY": 0.0,
            "LONG_SPIKE": 0.0,
            "SHORT_DROP": 0.0,
            "VWAP_UP": 0.0,
            "VWAP_DOWN": 0.0,
            "EXIT": 0.0,
        }

    def set_position(self, entry_price: float, lots: int, side: str = "long") -> None:
        self.pos_side = side if side in ("long", "short") else "long"
        self.pos_entry = entry_price
        self.pos_lots, self.pos_budget, self.pos_stop_price = calc_risk_plan(
            entry_price, lots, self.pos_side
        )
        if self.pos_side == "short":
            self.pos_tp1_price = round(entry_price * 0.985, 2)
            self.pos_breakeven = round(entry_price * 0.997, 2)
        else:
            self.pos_tp1_price = round(entry_price * 1.015, 2)
            self.pos_breakeven = round(entry_price * 1.003, 2)

        self.tp1_notified = False
        self.stop_notified = False
        self.watch_side = self.pos_side

    def clear_position(self) -> None:
        self.pos_side = None
        self.pos_entry = None
        self.pos_lots = 0
        self.pos_budget = DAILY_MAX_LOSS
        self.pos_stop_price = 0.0
        self.pos_tp1_price = 0.0
        self.pos_breakeven = 0.0
        self.tp1_notified = False
        self.stop_notified = False
        self.watch_side = None

    @property
    def display_name(self) -> str:
        return f"{self.code} {self.name}".strip()

    @property
    def vwap(self) -> float:
        return self.vwap_pv / self.vwap_v if self.vwap_v > 0 else 0.0

    def _cooldown_ok(self, key: str, ts: datetime) -> bool:
        return (ts.timestamp() - self.last_alert_ts[key]) >= COOLDOWN_SEC

    def update(self, name: str, price: float, cum_vol: int, ts: datetime) -> list[str]:
        if name and name != self.ex_ch:
            self.name = name.strip()
        alerts = []

        # 1. 指定持倉即時價位風控檢查（每 5 秒）
        if self.pos_entry is not None:
            alerts.extend(self._check_position_realtime(price, ts))

        # 計算增量成交量（張）
        delta_vol = 0 if self.prev_cum_vol is None else max(cum_vol - self.prev_cum_vol, 0)
        self.prev_cum_vol = cum_vol

        if delta_vol > 0:
            self.vwap_pv += price * delta_vol
            self.vwap_v += delta_vol

        # 2. 1分K 聚合與多空六大盤中訊號檢查
        m1_key = ts.strftime("%H:%M")
        if self.cur_1m is None:
            self.cur_1m = {"k": m1_key, "o": price, "h": price, "l": price, "c": price, "v": delta_vol}
        elif self.cur_1m["k"] != m1_key:
            closed_1m = self.cur_1m
            self.bars_1m.append(closed_1m)
            self.cur_1m = {"k": m1_key, "o": price, "h": price, "l": price, "c": price, "v": delta_vol}

            for msg in (
                self._check_1m_long_entry(closed_1m, ts),
                self._check_1m_short_entry(closed_1m, ts),
                self._check_volume_spike(closed_1m, ts),
                self._check_volume_drop(closed_1m, ts),
                self._check_vwap_breakout_up(closed_1m, ts),
                self._check_vwap_breakdown(closed_1m, ts),
            ):
                if msg:
                    alerts.append(msg)
        else:
            self.cur_1m["h"] = max(self.cur_1m["h"], price)
            self.cur_1m["l"] = min(self.cur_1m["l"], price)
            self.cur_1m["c"] = price
            self.cur_1m["v"] += delta_vol

        # 3. 5分K 聚合與多空移動停利檢查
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

    def _check_position_realtime(self, price: float, ts: datetime) -> list[str]:
        alerts = []
        is_short = self.pos_side == "short"
        side_label = "空單" if is_short else "多單"

        if is_short:
            gross_pnl = (self.pos_entry - price) * 1000 * self.pos_lots
            hit_stop = price >= self.pos_stop_price
            hit_tp1 = price <= self.pos_tp1_price
            action_word = "回補平倉"
        else:
            gross_pnl = (price - self.pos_entry) * 1000 * self.pos_lots
            hit_stop = price <= self.pos_stop_price
            hit_tp1 = price >= self.pos_tp1_price
            action_word = "賣出平倉"

        fee_tax = (self.pos_entry + price) * 500 * self.pos_lots * FEE_TAX_RATE
        net_pnl = round(gross_pnl - fee_tax)

        if not self.stop_notified and (hit_stop or net_pnl <= -self.pos_budget):
            self.stop_notified = True
            alerts.append(
                f"🚨 **【{side_label}觸及硬停損紅線】{self.display_name}**\n"
                f"⏰ 時間：{ts.strftime('%H:%M:%S')} | 現價：**{price}**（{side_label}進場 {self.pos_entry} × {self.pos_lots} 張）\n"
                f"💸 預估淨損益：**{net_pnl:+,} 元**（已觸及單筆停損預算 -{self.pos_budget} 元）\n"
                f"🛑 **紀律執行**：立刻確認{action_word}！若今日累計虧損達 -{DAILY_MAX_LOSS} 元請直接關機。"
            )

        if not self.tp1_notified and hit_tp1:
            self.tp1_notified = True
            alerts.append(
                f"💰 **【{side_label}達 1.5% 停利目標】{self.display_name}**\n"
                f"⏰ 時間：{ts.strftime('%H:%M:%S')} | 現價：**{price}**（{side_label}進場 {self.pos_entry} × {self.pos_lots} 張）\n"
                f"💵 預估淨獲利：**+{net_pnl:,} 元**\n"
                f"📌 **紀律提醒**：2 張以上可先{action_word}一半鎖利，剩餘部位停損移至保本價 **{self.pos_breakeven}**，切回 5分K 守 5MA！"
            )
        return alerts

    def _ma(self, bars: deque, n: int) -> float | None:
        if len(bars) < n:
            return None
        return sum(b["c"] for b in list(bars)[-n:]) / n

    def _avg_vol_prev3(self) -> float:
        if len(self.bars_1m) < 4:
            return 0.0
        prev3 = list(self.bars_1m)[-4:-1]
        return sum(b["v"] for b in prev3) / 3

    def _is_5m_bullish(self, price: float) -> bool:
        if self.vwap <= 0 or price < self.vwap:
            return False
        ma20 = self._ma(self.bars_5m, 20)
        if ma20 is not None:
            return price >= ma20
        ma5 = self._ma(self.bars_5m, 5)
        return ma5 is not None and price >= ma5

    def _is_5m_bearish(self, price: float) -> bool:
        if self.vwap <= 0 or price > self.vwap:
            return False
        ma20 = self._ma(self.bars_5m, 20)
        if ma20 is not None:
            return price <= ma20
        ma5 = self._ma(self.bars_5m, 5)
        return ma5 is not None and price <= ma5

    # === 多方訊號群 ===
    def _check_1m_long_entry(self, bar: dict, ts: datetime) -> str | None:
        if not self._cooldown_ok("LONG_ENTRY", ts) or len(self.bars_1m) < 5:
            return None
        c, o, l, v = bar["c"], bar["o"], bar["l"], bar["v"]
        if not self._is_5m_bullish(c):
            return None
        avg_v3 = self._avg_vol_prev3()
        if not (c > o and avg_v3 > 0 and v >= avg_v3 * VOL_SURGE_RATIO):
            return None
        ma_ref = self._ma(self.bars_5m, 5) or self._ma(self.bars_1m, 20)
        if ma_ref is None or abs(l - ma_ref) / ma_ref > MA_PROXIMITY_PCT:
            return None

        lots, budget, stop_price = calc_risk_plan(c, side="long")
        if self.pos_entry is None:
            self.watch_side = "long"
        self.last_alert_ts["LONG_ENTRY"] = ts.timestamp()

        return (
            f"🟢 **【多單進場訊號】{self.display_name}**\n"
            f"⏰ 時間：{ts.strftime('%H:%M')} | 現價：**{c}** | VWAP：{self.vwap:.2f}\n"
            f"📊 訊號：5分K站穩多方 ＋ 1分K回測支撐出量收紅（量比 {v/avg_v3:.1f}x）\n"
            f"🛡️ 風控紅線（單日上限 -{DAILY_MAX_LOSS}）：建議上限 **{lots} 張**｜單筆預算 -{budget}｜硬停損參考 **{stop_price}**\n"
            f"📌 紀律提醒：成交 30 秒內掛觸價停損，獲利後切回 **5分K** 守 5MA！"
        )

    def _check_volume_spike(self, bar: dict, ts: datetime) -> str | None:
        if not self._cooldown_ok("LONG_SPIKE", ts) or len(self.bars_1m) < 5:
            return None
        c, o, v = bar["c"], bar["o"], bar["v"]
        prev_c = list(self.bars_1m)[-2]["c"]
        avg_v3 = self._avg_vol_prev3()
        if avg_v3 <= 0 or v < avg_v3 * VOL_SPIKE_RATIO or c <= o:
            return None
        jump_pct = ((c - prev_c) / prev_c) * 100 if prev_c > 0 else 0.0
        if jump_pct < (1.2 if c < 50 else 0.8):
            return None

        lots, budget, stop_price = calc_risk_plan(c, side="long")
        self.last_alert_ts["LONG_SPIKE"] = ts.timestamp()
        return (
            f"⚡ **【多方量價急拉提醒】{self.display_name}**\n"
            f"⏰ 時間：{ts.strftime('%H:%M')} | 現價：**{c}**（單分急拉 **+{jump_pct:.2f}%**）| VWAP：{self.vwap:.2f}\n"
            f"📊 量能：單分成交量 **{v:,} 張**（前3分均量 **{v/avg_v3:.1f} 倍**）\n"
            f"🛡️ 風控紅線：多單上限 **{lots} 張**｜單筆預算 -{budget}｜硬停損參考 **{stop_price}**\n"
            f"📌 紀律提醒：勿無腦追高，等回測不破再切入！"
        )

    def _check_vwap_breakout_up(self, bar: dict, ts: datetime) -> str | None:
        if not self._cooldown_ok("VWAP_UP", ts) or len(self.bars_1m) < 5 or self.vwap <= 0:
            return None
        c, o, v = bar["c"], bar["o"], bar["v"]
        prev_c = list(self.bars_1m)[-2]["c"]
        avg_v3 = self._avg_vol_prev3()
        if prev_c <= self.vwap and c > self.vwap and c > o and avg_v3 > 0 and v >= avg_v3 * VOL_SURGE_RATIO:
            lots, budget, stop_price = calc_risk_plan(c, side="long")
            self.last_alert_ts["VWAP_UP"] = ts.timestamp()
            return (
                f"📈 **【突破 VWAP 轉強提醒】{self.display_name}**\n"
                f"⏰ 時間：{ts.strftime('%H:%M')} | 現價：**{c}** 站上 VWAP (**{self.vwap:.2f}**)\n"
                f"📊 量能：帶量收紅（量比 **{v/avg_v3:.1f}x**）\n"
                f"🛡️ 風控紅線：多單上限 **{lots} 張**｜單筆預算 -{budget}｜硬停損參考 **{stop_price}**\n"
                f"📌 紀律提醒：留意回測 VWAP 守穩再確認多方！"
            )
        return None

    # === 空方反邏輯訊號群 ===
    def _check_1m_short_entry(self, bar: dict, ts: datetime) -> str | None:
        if not self._cooldown_ok("SHORT_ENTRY", ts) or len(self.bars_1m) < 5:
            return None
        c, o, h, v = bar["c"], bar["o"], bar["h"], bar["v"]
        if not self._is_5m_bearish(c):
            return None
        avg_v3 = self._avg_vol_prev3()
        if not (c < o and avg_v3 > 0 and v >= avg_v3 * VOL_SURGE_RATIO):
            return None
        ma_ref = self._ma(self.bars_5m, 5) or self._ma(self.bars_1m, 20)
        if ma_ref is None or abs(h - ma_ref) / ma_ref > MA_PROXIMITY_PCT:
            return None

        lots, budget, stop_price = calc_risk_plan(c, side="short")
        if self.pos_entry is None:
            self.watch_side = "short"
        self.last_alert_ts["SHORT_ENTRY"] = ts.timestamp()

        return (
            f"🔴 **【空單進場訊號】{self.display_name}**\n"
            f"⏰ 時間：{ts.strftime('%H:%M')} | 現價：**{c}** | VWAP：{self.vwap:.2f}\n"
            f"📊 訊號：5分K壓在空方 ＋ 1分K反彈遇壓出量收黑（量比 {v/avg_v3:.1f}x）\n"
            f"🛡️ 風控紅線（單日上限 -{DAILY_MAX_LOSS}）：建議上限 **{lots} 張**｜單筆預算 -{budget}｜空單硬停損 **{stop_price}**\n"
            f"📌 紀律提醒：先賣後買成交 30 秒內掛觸價停損，獲利後切回 **5分K** 守 5MA！"
        )

    def _check_volume_drop(self, bar: dict, ts: datetime) -> str | None:
        if not self._cooldown_ok("SHORT_DROP", ts) or len(self.bars_1m) < 5:
            return None
        c, o, v = bar["c"], bar["o"], bar["v"]
        prev_c = list(self.bars_1m)[-2]["c"]
        avg_v3 = self._avg_vol_prev3()
        if avg_v3 <= 0 or v < avg_v3 * VOL_SPIKE_RATIO or c >= o:
            return None
        drop_pct = ((prev_c - c) / prev_c) * 100 if prev_c > 0 else 0.0
        if drop_pct < (1.2 if c < 50 else 0.8):
            return None

        lots, budget, stop_price = calc_risk_plan(c, side="short")
        self.last_alert_ts["SHORT_DROP"] = ts.timestamp()
        return (
            f"💥 **【空方量價急殺提醒】{self.display_name}**\n"
            f"⏰ 時間：{ts.strftime('%H:%M')} | 現價：**{c}**（單分急殺 **-{drop_pct:.2f}%**）| VWAP：{self.vwap:.2f}\n"
            f"📊 量能：單分成交量 **{v:,} 張**（前3分均量 **{v/avg_v3:.1f} 倍**）\n"
            f"🛡️ 風控紅線：空單上限 **{lots} 張**｜單筆預算 -{budget}｜空單硬停損 **{stop_price}**\n"
            f"📌 紀律提醒：勿直接追殺在最低點，等反彈不過壓再切入（留意是否禁平盤下放空）！"
        )

    def _check_vwap_breakdown(self, bar: dict, ts: datetime) -> str | None:
        if not self._cooldown_ok("VWAP_DOWN", ts) or len(self.bars_1m) < 5 or self.vwap <= 0:
            return None
        c, o, v = bar["c"], bar["o"], bar["v"]
        prev_c = list(self.bars_1m)[-2]["c"]
        avg_v3 = self._avg_vol_prev3()
        if prev_c >= self.vwap and c < self.vwap and c < o and avg_v3 > 0 and v >= avg_v3 * VOL_SURGE_RATIO:
            lots, budget, stop_price = calc_risk_plan(c, side="short")
            self.last_alert_ts["VWAP_DOWN"] = ts.timestamp()
            return (
                f"📉 **【跌破 VWAP 轉弱提醒】{self.display_name}**\n"
                f"⏰ 時間：{ts.strftime('%H:%M')} | 現價：**{c}** 跌破 VWAP (**{self.vwap:.2f}**)\n"
                f"📊 量能：帶量收黑（量比 **{v/avg_v3:.1f}x**）\n"
                f"🛡️ 風控紅線：空單上限 **{lots} 張**｜單筆預算 -{budget}｜空單硬停損 **{stop_price}**\n"
                f"📌 紀律提醒：留意反抽 VWAP 不過再確認空方！"
            )
        return None

    # === 5分K 雙向移動停利 ===
    def _check_5m_exit(self, bar: dict, ts: datetime) -> str | None:
        if self.pos_entry is None or self.watch_side is None:
            return None
        if not self._cooldown_ok("EXIT", ts):
            return None

        ma5 = self._ma(self.bars_5m, 5)
        if ma5 is None:
            return None

        if self.watch_side == "long" and bar["c"] < ma5:
            if self.pos_entry is None:
                self.watch_side = None
            self.last_alert_ts["EXIT"] = ts.timestamp()
            return (
                f"🟠 **【多單 5分K 移動停利／轉弱警示】{self.display_name}**\n"
                f"⏰ 時間：{ts.strftime('%H:%M')} | 5分K收盤：**{bar['c']}** ＜ 5分K 5MA ({ma5:.2f})\n"
                f"📌 紀律提醒：依守則執行多單停利或平倉，嚴禁凹單！"
            )

        if self.watch_side == "short" and bar["c"] > ma5:
            if self.pos_entry is None:
                self.watch_side = None
            self.last_alert_ts["EXIT"] = ts.timestamp()
            return (
                f"🟠 **【空單 5分K 移動停利／轉強警示】{self.display_name}**\n"
                f"⏰ 時間：{ts.strftime('%H:%M')} | 5分K收盤：**{bar['c']}** ＞ 5分K 5MA ({ma5:.2f})\n"
                f"📌 紀律提醒：空方動能轉弱，依守則執行空單回補停利，嚴禁硬扛軋空！"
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


def apply_hot_position(
    pos: dict | None,
    ex_ch_list: list[str],
    trackers: dict[str, StockTracker],
) -> str:
    """將熱同步取得的新持倉套用至 trackers，並回傳 Discord 通知文字"""
    for t in trackers.values():
        if t.pos_entry is not None:
            t.clear_position()

    if not pos:
        return "✅ **【熱同步】試算表持倉已清空**，切回純觀察模式（K 棒與 5MA 持續累積中）。"

    code = pos["code"]
    if code not in trackers:
        ex_ch_list.append(code)
        trackers[code] = StockTracker(code)

    t = trackers[code]
    t.set_position(pos["entry_price"], pos["lots"], pos["side"])
    side_tag = "放空" if pos["side"] == "short" else "做多"
    return (
        f"🔄 **【熱同步】已無縫接手【{side_tag}】持倉**：{t.display_name}｜進場 **{t.pos_entry}** × **{t.pos_lots} 張**\n"
        f"   ├ 🚨 硬停損參考：**{t.pos_stop_price}**（預算 -{t.pos_budget}）\n"
        f"   └ 💰 1.5% 停利：**{t.pos_tp1_price}**（保本價 {t.pos_breakeven}）｜K 棒與 5MA 不中斷"
    )


def build_trackers() -> tuple[list[str], dict[str, StockTracker], str]:
    raw_list = os.getenv("DAYTRADE_WATCHLIST", DEFAULT_WATCHLIST)
    ex_ch_list = [normalize_ex_ch(x) for x in raw_list.split(",") if x.strip()]

    pos_side = normalize_side(os.getenv("POS_SIDE", "做多"))
    pos_code = normalize_ex_ch(os.getenv("POS_CODE", ""))
    pos_price_str = os.getenv("POS_ENTRY_PRICE", "").strip()
    pos_lots_str = os.getenv("POS_LOTS", "1").strip()

    if pos_code and pos_code not in ex_ch_list:
        ex_ch_list.append(pos_code)

    trackers = {code: StockTracker(code) for code in ex_ch_list}
    pos_summary = ""

    if pos_code and pos_price_str:
        try:
            entry_p = float(pos_price_str)
            lots = max(int(float(pos_lots_str or "1")), 1)
            t = trackers[pos_code]
            t.set_position(entry_p, lots, pos_side)
            side_tag = "放空" if pos_side == "short" else "做多"
            pos_summary = (
                f"\n🎯 **已啟用【{side_tag}】持倉監控**：{t.display_name}｜進場 **{entry_p}** × **{t.pos_lots} 張**\n"
                f"   ├ 🚨 硬停損參考：**{t.pos_stop_price}**（預算 -{t.pos_budget}）\n"
                f"   └ 💰 1.5% 停利：**{t.pos_tp1_price}**（保本價 {t.pos_breakeven}）"
            )
        except ValueError:
            pos_summary = "\n⚠️ 持倉參數格式錯誤，已略過持倉監控（僅維持觀察清單監控）。"

    return ex_ch_list, trackers, pos_summary

def _safe_float(val, default: float = 0.0) -> float:
    try:
        v = float(str(val).split("_")[0])
        return v if v > 0 else default
    except (ValueError, TypeError):
        return default


def build_closing_briefing(sess: requests.Session, trackers: dict, now: datetime) -> str:
    """13:20 資訊收執後，彙整大盤與監控個股趨勢及 13:25-13:30 預估收盤區間（3-5 句簡報）。"""
    sentences = []

    # 1. 大盤加權指數
    try:
        idx_rows = fetch_mis(sess, ["tse_t00.tw"])
        row = idx_rows[0] if idx_rows else {}
        idx_c = _safe_float(row.get("z")) or _safe_float(row.get("o"))
        idx_y = _safe_float(row.get("y"))
        idx_h = _safe_float(row.get("h"), idx_c)
        idx_l = _safe_float(row.get("l"), idx_c)
        if idx_c > 0 and idx_y > 0:
            chg = idx_c - idx_y
            chg_pct = chg / idx_y * 100
            pos_pct = (idx_c - idx_l) / (idx_h - idx_l) if idx_h > idx_l else 0.5
            if chg_pct >= 0.3 and pos_pct >= 0.6:
                idx_trend = "偏多收高"
                low_est, high_est = idx_c * 0.999, idx_c * 1.002
            elif chg_pct <= -0.3 and pos_pct <= 0.4:
                idx_trend = "偏空收低"
                low_est, high_est = idx_c * 0.998, idx_c * 1.001
            else:
                idx_trend = "區間震盪"
                low_est, high_est = idx_c * 0.9985, idx_c * 1.0015
            sentences.append(
                f"1️⃣ 大盤加權現報 **{idx_c:,.1f}**（{chg:+.1f} / {chg_pct:+.2f}%），"
                f"處日內 {pos_pct*100:.0f}% 位階呈**{idx_trend}**，預估 13:25–13:30 收在 **{low_est:,.0f}～{high_est:,.0f}**。"
            )
        else:
            sentences.append("1️⃣ 大盤加權 13:20 即時報價暫缺，以下僅就監控個股進行尾盤研判。")
    except Exception as e:
        print(f"[WARN] 13:20 大盤抓取失敗: {e}", flush=True)
        sentences.append("1️⃣ 大盤加權 13:20 查詢異常，以下僅就監控個股進行尾盤研判。")

    # 2. 監控個股多空分組與預估收盤區間
    bulls, bears, flats, holdings = [], [], [], []
    for t in trackers.values():
        c = t.cur_1m["c"] if t.cur_1m else (t.bars_1m[-1]["c"] if t.bars_1m else 0.0)
        if c <= 0:
            continue
        ma5 = t._ma(t.bars_5m, 5) or t.vwap or c
        vwap = t.vwap if t.vwap > 0 else c

        # 以近 6 根 5 分 K（約 30 分鐘）平均震幅推算最後 5 分鐘波動，限制在 0.3%～0.8%
        recent_5m = list(t.bars_5m)[-6:]
        if recent_5m:
            avg_rng = sum(b["h"] - b["l"] for b in recent_5m) / len(recent_5m)
            half_band = max(c * 0.003, min(avg_rng * 0.8, c * 0.008))
        else:
            half_band = c * 0.004

        if c >= vwap and c >= ma5:
            lo, hi = round(c - half_band * 0.6, 2), round(c + half_band, 2)
            bulls.append(f"{t.display_name}（現 {c:.2f}，估 {lo:.2f}～{hi:.2f}）")
        elif c <= vwap and c <= ma5:
            lo, hi = round(c - half_band, 2), round(c + half_band * 0.6, 2)
            bears.append(f"{t.display_name}（現 {c:.2f}，估 {lo:.2f}～{hi:.2f}）")
        else:
            lo, hi = round(c - half_band * 0.8, 2), round(c + half_band * 0.8, 2)
            flats.append(f"{t.display_name}（現 {c:.2f}，估 {lo:.2f}～{hi:.2f}）")

        if t.pos_entry is not None:
            side_txt = "放空" if t.pos_side == "short" else "做多"
            holdings.append(f"{t.display_name}（{side_txt}成本 {t.pos_entry}）")

    num = 2
    if bulls:
        sentences.append(f"{num}️⃣ **偏多收高**（站穩 VWAP＋5分K 5MA）：{'、'.join(bulls)}。")
        num += 1
    if bears:
        sentences.append(f"{num}️⃣ **偏空收低**（壓在 VWAP＋5分K 5MA 下）：{'、'.join(bears)}。")
        num += 1
    if flats:
        sentences.append(f"{num}️⃣ **尾盤震盪**（均線與 VWAP 糾結）：{'、'.join(flats)}。")
        num += 1

    # 3. 尾盤紀律提醒
    if holdings:
        sentences.append(
            f"📌 **尾盤紀律**：目前持有 {'、'.join(holdings)}，請於 13:25 試撮前確認平倉或留倉計畫。"
        )
    else:
        sentences.append(
            "📌 **尾盤紀律**：目前空手觀察，13:20 後不追最後 5 分鐘急拉急殺，靜待 13:25 收盤定價。"
        )

    return f"📊 **【13:20 尾盤趨勢與收盤區間簡報】**（{now.strftime('%H:%M')}）\n" + "\n".join(sentences)
    
def run_monitor() -> None:
    if datetime.now(TZ).weekday() >= 5:
        print("[INFO] 今日為週末休市，監控直接結束。", flush=True)
        return

    ex_ch_list, trackers, pos_summary = build_trackers()
    hot_sync = PositionHotSync(os.getenv("POS_SHEET_CSV_URL", ""), interval_sec=HOT_SYNC_SEC)
    sess = create_mis_session()
    empty_streak = 0
    got_any_data = False
    first_try_ts = None
    last_heartbeat_ts = 0.0
    closing_briefing_sent = False  # 👈 新增這一行

    # 啟動時先同步一次試算表（若已有填寫持倉直接套用）
    hot_status = ""
    if hot_sync.enabled:
        init_pos, _, err = hot_sync.fetch_now()
        if err:
            hot_status = f"\n⚠️ **Google 試算表熱同步連線異常**（將持續重試）：{err}"
        elif init_pos:
            hot_status = "\n" + apply_hot_position(init_pos, ex_ch_list, trackers)
        else:
            hot_status = "\n🔄 **Google 試算表熱同步已啟用**（每 15 秒檢查，盤中填單免重啟）"

    watch_display = "、".join(t.display_name for t in trackers.values())
    post_discord(
        f"🔔 **台股當沖多空雙向監控啟動**\n"
        f"監控標的（進場／急拉急殺／突破跌破VWAP）：{watch_display}\n"
        f"單日風控紅線：**-{DAILY_MAX_LOSS} 元**（百元股限 1 張／50元以下限 2 槍）"
        f"{pos_summary}{hot_status}"
    )

    while True:
        now = datetime.now(TZ)
        if now.time() < START_TIME:
            time.sleep(10)
            continue
        if now.time() >= END_TIME:
            post_discord("🏁 **13:25 收盤試撮前，當沖監控自動結束。** 請確認多空部位全數平倉或依計畫留倉。")
            break

        # 盤中每 15 秒檢查 Google 試算表持倉變動
        if hot_sync.enabled:
            pos, pos_changed = hot_sync.sync_if_due()
            if pos_changed:
                post_discord(apply_hot_position(pos, ex_ch_list, trackers))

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
        today_str = now.strftime("%Y%m%d")
        for row in rows:
            if row.get("d", "") != today_str:
                continue
            z = row.get("z", "-")
            v = row.get("v", "-")
            if v == "-":
                continue
            try:
                cum_vol = int(v)
            except ValueError:
                continue
            # 優先取成交價 z；若 MIS 回傳 "-" 或 0，則依序改取有效買價 b、賣價 a
            price = 0.0
            candidates = [
                z,
                row.get("b", "-").split("_")[0],
                row.get("a", "-").split("_")[0],
            ]
            for c_str in candidates:
                if c_str and c_str != "-":
                    try:
                        val = float(c_str)
                        if val > 0:
                            price = val
                            break
                    except ValueError:
                        continue
            if price <= 0:
                continue
                
            if cum_vol > 0:
                got_any_data = True

            t_dt = now
            code = f"{row.get('ex', 'tse')}_{row.get('c', '')}.tw"
            if code in trackers:
                alerts = trackers[code].update(row.get("n", ""), price, cum_vol, t_dt)
                for msg in alerts:
                    post_discord(msg)

        if not closing_briefing_sent and got_any_data and (13, 20) <= (now.hour, now.minute) < (13, 25):
            closing_briefing_sent = True
            post_discord(build_closing_briefing(sess, trackers, now))

        if time.time() - last_heartbeat_ts >= HEARTBEAT_SEC:
            last_heartbeat_ts = time.time()
            summary = " | ".join(
                f"{t.code}: 現價={t.cur_1m['c'] if t.cur_1m else '-'} VWAP={t.vwap:.2f} (1m:{len(t.bars_1m)}/5m:{len(t.bars_5m)})"
                for t in trackers.values()
            )
            print(f"[HEARTBEAT {now.strftime('%H:%M:%S')}] {summary}", flush=True)

        time.sleep(POLL_SEC)


if __name__ == "__main__":
    if "--test" in sys.argv:
        ex_ch_list, trackers, pos_summary = build_trackers()
        hot_sync = PositionHotSync(os.getenv("POS_SHEET_CSV_URL", ""))
        hot_test = ""
        if hot_sync.enabled:
            pos, _, err = hot_sync.fetch_now()
            if err:
                hot_test = f"\n❌ **熱同步 CSV 讀取失敗**：{err}"
            elif pos:
                hot_test = "\n" + apply_hot_position(pos, ex_ch_list, trackers)
            else:
                hot_test = "\n✅ **熱同步 CSV 連線正常**（目前試算表第 2 列為空，純觀察模式）"

        watch_display = "、".join(t.display_name for t in trackers.values())
        l_lots, l_budget, l_stop = calc_risk_plan(100.0, side="long")
        s_lots, s_budget, s_stop = calc_risk_plan(100.0, side="short")
        post_discord(
            f"✅ **當沖多空雙向監控測試訊息**\n"
            f"監控標的：{watch_display}\n"
            f"100元多單風控 → 上限 {l_lots} 張｜預算 -{l_budget}｜硬停損 {l_stop}\n"
            f"100元空單風控 → 上限 {s_lots} 張｜預算 -{s_budget}｜硬停損 {s_stop}"
            f"{pos_summary}{hot_test}"
        )
        sys.exit(0)
    run_monitor()
