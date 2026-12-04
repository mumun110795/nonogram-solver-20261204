// Nonogram solver (candidate L, round 9 = candidate K + a mid-tier core
// tail): exact line deduction (forward/backward
// placement DP) propagated to a fixpoint; small/mid tiers add probing + DFS
// (candidate F machinery). Mid tier: after BP3/BP2, G runs under a
// cumulative ceiling (G_MID_CEIL) and a lambda-0.6/90 core tail
// (TAIL_MID) finishes the BP/G-resistant mid class. Big tier: BP-guided decimation portfolio (v2), then
// G's engine with round-8 budget caps (per-attempt budgets + a cumulative
// ceiling — the census showed every restart solve lands <= +29,076 into its
// attempt, so the caps only cut failure burn), then a MULTI-FRONTIER tail:
// decimation frontiers from several BP fixed points (lambda 0.7 / 0.85 / 0.75),
// each cut to its conf >= 0.49 core and finished by an exact dynamic DFS with
// a measured descent gate (probe minU <= 110 continues; proven-poisoned cores
// route to the next fixed point; high-floor profiles hand off), and finally a
// bounded deterministic LNS walk on paths with genuine budget slack.
// Soundness: a grid is returned only when exact propagation completed it AND a
// full run-check against every clue passes. All budgets are counted in work
// units (line deductions; a weighted placement count costs 3), never the
// clock, so two runs of the same input write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// Engine notes: candidate F = exact propagation + probing/DFS tiers;
// candidate G = BP decimation + checkpointed repair; v2/BP2 = converged-BP
// cautious decimation; BP3 = probe-gated frontier.

const U = 0, F = 1, E = 2;
// CONFIG (tournament knobs)
const CFG = { branch: 1, valueOrder: [F, E], pool: 680000, probeMinYield: 0.02 };
// Tier caps by puzzle area. Small: propagation alone. Mid: BP first, F machinery as
// fallback inside the same tier budget. Big: BP engine (decimation + repair DFS).
function tierOf(area) {
  if (area < 900) return { cap: 3000, bpCap: 0, probeShare: 0 };
  if (area < 2600) return { cap: 190000, bpCap: 175000, probeShare: 0.85 };
  return { cap: 480000, bpCap: 480000, probeShare: 0 };
}

function parse(text) {
  const lines = text.trim().split('\n');
  const [w, h] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    w, h,
    rows: lines.slice(1, 1 + h).map(clue),
    cols: lines.slice(1 + h, 1 + h + w).map(clue),
  };
}

// Deduce one line: cells a[0..L) with clue b. Writes deductions into out; false = contradiction.
function deduce(a, b, out, scratch) {
  const L = a.length, k = b.length;
  const { pE, pF, fwd, bwd, fill } = scratch;
  pE[0] = 0; pF[0] = 0;
  for (let i = 0; i < L; i++) {
    pE[i + 1] = pE[i] + (a[i] === E ? 1 : 0);
    pF[i + 1] = pF[i] + (a[i] === F ? 1 : 0);
  }
  const noE = (s, e) => pE[e] - pE[s] === 0;
  const noF = (s, e) => pF[e] - pF[s] === 0;
  const W = L + 1;
  // fwd[j*W+i]: blocks 0..j-1 fit in [0..i), cell i-1 not inside a block.
  for (let i = 0; i <= L; i++) fwd[i] = noF(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = b[j - 1];
    fwd[j * W] = j === 0 ? 1 : 0;
    for (let i = 1; i <= L; i++) {
      let ok = fwd[j * W + i - 1] === 1 && a[i - 1] !== F;
      const s = i - len;
      if (!ok && s >= 0 && noE(s, i)) {
        ok = s === 0 ? fwd[(j - 1) * W] === 1
          : a[s - 1] !== F && fwd[(j - 1) * W + s - 1] === 1;
      }
      fwd[j * W + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W + L] !== 1) return false;
  // bwd[j*W2+i]: blocks j..k-1 fit in [i..L), cell i not inside a block. Stride L+2: index L+1 is read.
  const W2 = L + 2;
  for (let i = 0; i <= L + 1; i++) bwd[k * W2 + i] = noF(Math.min(i, L), L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = b[j];
    bwd[j * W2 + L + 1] = 0;
    bwd[j * W2 + L] = 0; // blocks j..k-1 (at least one) cannot fit in an empty suffix
    for (let i = L - 1; i >= 0; i--) {
      let ok = a[i] !== F && bwd[j * W2 + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noE(i, e)) {
        ok = e === L ? bwd[(j + 1) * W2 + L] === 1
          : a[e] !== F && bwd[(j + 1) * W2 + e + 1] === 1;
      }
      bwd[j * W2 + i] = ok ? 1 : 0;
    }
  }
  fill.fill(0, 0, L + 1);
  for (let j = 0; j < k; j++) {
    const len = b[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noE(s, s + len)) continue;
      const left = s === 0 ? fwd[j * W] === 1 : a[s - 1] !== F && fwd[j * W + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = e === L ? bwd[(j + 1) * W2 + L] === 1 : a[e] !== F && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      fill[s]++; fill[e]--;
    }
  }
  let run = 0;
  for (let x = 0; x < L; x++) {
    run += fill[x];
    const canF = run > 0;
    let canE = false;
    if (a[x] !== F) {
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W + x] === 1 && bwd[j * W2 + x + 1] === 1) { canE = true; break; }
      }
    }
    if (!canF && !canE) return false;
    out[x] = canF && canE ? U : canF ? F : E;
  }
  return true;
}

function makeScratch(maxL, maxK) {
  return {
    pE: new Int32Array(maxL + 1), pF: new Int32Array(maxL + 1),
    fwd: new Uint8Array((maxK + 1) * (maxL + 1)), bwd: new Uint8Array((maxK + 1) * (maxL + 2)),
    fill: new Int32Array(maxL + 1),
    line: new Int8Array(maxL), out: new Int8Array(maxL),
  };
}

// Propagate to fixpoint. Returns 'solved' | 'stuck' | 'contradiction'. Counts line deductions.
function propagate(p, g, st, dirtyR, dirtyC) {
  const { w: W, h: H } = p;
  const sc = st.scratch;
  let anyR = dirtyR, anyC = dirtyC;
  for (;;) {
    let moved = false;
    if (anyR) {
      for (let y = 0; y < H; y++) {
        if (!anyR[y]) continue;
        anyR[y] = 0;
        for (let x = 0; x < W; x++) sc.line[x] = g[y * W + x];
        if (++st.work > st.cap) return 'stuck';
        if (!deduce(sc.line.subarray(0, W), p.rows[y], sc.out.subarray(0, W), sc)) return 'contradiction';
        for (let x = 0; x < W; x++) {
          if (sc.out[x] !== sc.line[x]) { g[y * W + x] = sc.out[x]; anyC[x] = 1; moved = true; }
        }
      }
    }
    if (anyC) {
      for (let x = 0; x < W; x++) {
        if (!anyC[x]) continue;
        anyC[x] = 0;
        for (let y = 0; y < H; y++) sc.line[y] = g[y * W + x];
        if (++st.work > st.cap) return 'stuck';
        if (!deduce(sc.line.subarray(0, H), p.cols[x], sc.out.subarray(0, H), sc)) return 'contradiction';
        for (let y = 0; y < H; y++) {
          if (sc.out[y] !== sc.line[y]) { g[y * W + x] = sc.out[y]; anyR[y] = 1; moved = true; }
        }
      }
    }
    if (!moved) break;
  }
  for (let i = 0; i < g.length; i++) if (g[i] === U) return 'stuck';
  return 'solved';
}

function branchCell(p, g) {
  const { w: W, h: H } = p;
  let best = -1, bestN = Infinity;
  if (CFG.branch === 1) {
    for (let y = 0; y < H; y++) {
      let n = 0, first = -1;
      for (let x = 0; x < W; x++) if (g[y * W + x] === U) { n++; if (first < 0) first = y * W + x; }
      if (n > 0 && n < bestN) { bestN = n; best = first; }
    }
    for (let x = 0; x < W; x++) {
      let n = 0, first = -1;
      for (let y = 0; y < H; y++) if (g[y * W + x] === U) { n++; if (first < 0) first = y * W + x; }
      if (n > 0 && n < bestN) { bestN = n; best = first; }
    }
  } else {
    // branch 2: middle unknown of the most constrained line
    let bestLine = null;
    for (let y = 0; y < H; y++) {
      let n = 0; for (let x = 0; x < W; x++) if (g[y * W + x] === U) n++;
      if (n > 0 && n < bestN) { bestN = n; bestLine = ['r', y]; }
    }
    for (let x = 0; x < W; x++) {
      let n = 0; for (let y = 0; y < H; y++) if (g[y * W + x] === U) n++;
      if (n > 0 && n < bestN) { bestN = n; bestLine = ['c', x]; }
    }
    if (bestLine) {
      const cells = [];
      if (bestLine[0] === 'r') { const y = bestLine[1]; for (let x = 0; x < W; x++) if (g[y * W + x] === U) cells.push(y * W + x); }
      else { const x = bestLine[1]; for (let y = 0; y < H; y++) if (g[y * W + x] === U) cells.push(y * W + x); }
      best = cells[cells.length >> 1];
    }
  }
  return best;
}

// Probing: for each unknown cell, tentatively assign both values and propagate.
// A contradiction fixes the opposite value; cells both trials agree on are fixed too.
// Rounds repeat while the yield stays worth the work. Returns propagate status.
function probePhase(p, g, st) {
  const { w: W, h: H } = p;
  const probeCap = Math.min(st.cap, st.work + Math.floor(st.probeShare * st.cap));
  const countU = () => { let n = 0; for (let i = 0; i < g.length; i++) if (g[i] === U) n++; return n; };
  for (;;) {
    if (st.work > probeCap) return 'stuck';
    const before = countU();
    if (before === 0) return 'solved';
    let status = 'stuck';
    let broke = false;
    for (let i = 0; i < g.length && !broke; i++) {
      if (g[i] !== U) continue;
      if (st.work > probeCap) { broke = true; break; }
      let contra = 0, fixVal = -1;
      const trials = [];
      for (const v of [F, E]) {
        const g2 = g.slice();
        g2[i] = v;
        const r2 = new Uint8Array(H), c2 = new Uint8Array(W);
        r2[(i / W) | 0] = 1; c2[i % W] = 1;
        const s = propagate(p, g2, st, r2, c2);
        if (s === 'contradiction') { contra++; fixVal = v === F ? E : F; }
        else if (s === 'solved') { g.set(g2); return 'solved'; }
        else trials.push(g2);
        if (st.work > st.cap) return 'stuck';
      }
      if (contra === 2) return 'contradiction';
      if (contra === 1) {
        g[i] = fixVal;
        const r2 = new Uint8Array(H), c2 = new Uint8Array(W);
        r2[(i / W) | 0] = 1; c2[i % W] = 1;
        status = propagate(p, g, st, r2, c2);
        if (status !== 'stuck') return status;
      } else if (trials.length === 2) {
        const r2 = new Uint8Array(H), c2 = new Uint8Array(W);
        let any = false;
        for (let j = 0; j < g.length; j++) {
          if (g[j] === U && trials[0][j] !== U && trials[0][j] === trials[1][j]) {
            g[j] = trials[0][j]; r2[(j / W) | 0] = 1; c2[j % W] = 1; any = true;
          }
        }
        if (any) {
          status = propagate(p, g, st, r2, c2);
          if (status !== 'stuck') return status;
        }
      }
    }
    const fixed = before - countU();
    if (fixed < Math.max(8, Math.floor(CFG.probeMinYield * before))) return 'stuck';
  }
}

function solveF(p, st) {
  const { w: W, h: H } = p;
  const root = new Int8Array(W * H);
  const dr = new Uint8Array(H).fill(1), dc = new Uint8Array(W).fill(1);
  const status = propagate(p, root, st, dr, dc);
  if (status !== 'stuck') return status === 'solved' ? root : null;
  const ps = probePhase(p, root, st);
  if (ps !== 'stuck') return ps === 'solved' ? root : null;
  if (st.work > st.cap) return null;
  // DFS with an explicit stack of {grid, cell, nextValueIndex}
  const stack = [{ g: root, cell: branchCell(p, root), vi: 0 }];
  while (stack.length) {
    const top = stack[stack.length - 1];
    if (top.cell < 0 || top.vi >= CFG.valueOrder.length) { stack.pop(); continue; }
    const v = CFG.valueOrder[top.vi++];
    const g = top.g.slice();
    g[top.cell] = v;
    const r2 = new Uint8Array(H), c2 = new Uint8Array(W);
    r2[(top.cell / W) | 0] = 1; c2[top.cell % W] = 1;
    const s = propagate(p, g, st, r2, c2);
    if (s === 'solved') return g;
    if (s === 'stuck' && st.work <= st.cap) stack.push({ g, cell: branchCell(p, g), vi: 0 });
  }
  return null;
}

// Full run-check: every row/column's filled runs must equal its clue exactly.
function verify(p, g) {
  const { w: W, h: H } = p;
  const runs = [];
  for (let y = 0; y < H; y++) {
    runs.length = 0;
    let cur = 0;
    for (let x = 0; x < W; x++) {
      if (g[y * W + x] === F) cur++;
      else if (cur) { runs.push(cur); cur = 0; }
    }
    if (cur) runs.push(cur);
    const c = p.rows[y];
    if (runs.length !== c.length) return false;
    for (let j = 0; j < c.length; j++) if (runs[j] !== c[j]) return false;
  }
  for (let x = 0; x < W; x++) {
    runs.length = 0;
    let cur = 0;
    for (let y = 0; y < H; y++) {
      if (g[y * W + x] === F) cur++;
      else if (cur) { runs.push(cur); cur = 0; }
    }
    if (cur) runs.push(cur);
    const c = p.cols[x];
    if (runs.length !== c.length) return false;
    for (let j = 0; j < c.length; j++) if (runs[j] !== c[j]) return false;
  }
  return true;
}

// ---------------- BP engine (candidate G) ----------------
// Weighted placement counting: same forward/backward DP as deduce(), but over
// per-cell weights wF/wE. Returns total placement weight; cs.fc[x] = weighted
// filled-count of cell x. Block weights are direct products over the block span
// (no prefix products — those underflowed to 0 and poisoned beliefs with NaNs).
function makeWScratch(maxL, maxK) {
  return {
    pE: new Int32Array(maxL + 1), pF: new Int32Array(maxL + 1),
    fwd: new Float64Array((maxK + 1) * (maxL + 1)), bwd: new Float64Array((maxK + 1) * (maxL + 2)),
    fc: new Float64Array(maxL),
    PF: new Float64Array(maxL + 1), PE: new Float64Array(maxL + 1), df: new Float64Array(maxL + 1),
  };
}

function countLineW(a, b, wF, wE, cs) {
  const L = a.length, k = b.length;
  const { pE, pF, fwd, bwd, fc, PF, PE, df } = cs;
  pE[0] = 0; pF[0] = 0; PF[0] = 1; PE[0] = 1;
  for (let i = 0; i < L; i++) {
    pE[i + 1] = pE[i] + (a[i] === E ? 1 : 0);
    pF[i + 1] = pF[i] + (a[i] === F ? 1 : 0);
    PF[i + 1] = PF[i] * wF[i];
    PE[i + 1] = PE[i] * wE[i];
  }
  const noE = (s, e) => pE[e] - pE[s] === 0;
  const noF = (s, e) => pF[e] - pF[s] === 0;
  // Prefix-product ratios replace the O(len) block/gap product loops.
  // Weights are clamped to [0.001, 0.999] by every caller, so a prefix
  // product over <=70 cells stays >= 1e-210: no zero division, no NaN.
  const blockProd = (s, e) => PF[e] / PF[s];
  const gapProd = (s, e) => PE[e] / PE[s];
  const Wd = L + 1;
  for (let i = 0; i <= L; i++) fwd[i] = noF(0, i) ? gapProd(0, i) : 0;
  for (let j = 1; j <= k; j++) {
    const len = b[j - 1];
    fwd[j * Wd] = 0;
    for (let i = 1; i <= L; i++) {
      let v = a[i - 1] !== F ? fwd[j * Wd + i - 1] * wE[i - 1] : 0;
      const s = i - len;
      if (s >= 0 && noE(s, i)) {
        const left = s === 0 ? fwd[(j - 1) * Wd] : (a[s - 1] !== F ? fwd[(j - 1) * Wd + s - 1] * wE[s - 1] : 0);
        v += left * blockProd(s, i);
      }
      fwd[j * Wd + i] = v;
    }
  }
  const total = fwd[k * Wd + L];
  fc.fill(0, 0, L);
  if (total === 0) return 0;
  const W2 = L + 2;
  for (let i = 0; i <= L + 1; i++) bwd[k * W2 + i] = noF(Math.min(i, L), L) ? gapProd(Math.min(i, L), L) : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = b[j];
    bwd[j * W2 + L + 1] = 0; bwd[j * W2 + L] = 0;
    for (let i = L - 1; i >= 0; i--) {
      let v = a[i] !== F ? bwd[j * W2 + i + 1] * wE[i] : 0;
      const e = i + len;
      if (e <= L && noE(i, e)) {
        const right = e === L ? bwd[(j + 1) * W2 + L] : (a[e] !== F ? bwd[(j + 1) * W2 + e + 1] * wE[e] : 0);
        v += right * blockProd(i, e);
      }
      bwd[j * W2 + i] = v;
    }
  }
  df.fill(0, 0, L + 1);
  for (let j = 0; j < k; j++) {
    const len = b[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noE(s, s + len)) continue;
      const left = s === 0 ? fwd[j * Wd] : (a[s - 1] !== F ? fwd[j * Wd + s - 1] * wE[s - 1] : 0);
      if (left === 0) continue;
      const e = s + len;
      const right = e === L ? bwd[(j + 1) * W2 + L] : (a[e] !== F ? bwd[(j + 1) * W2 + e + 1] * wE[e] : 0);
      if (right === 0) continue;
      const wgt = left * right * blockProd(s, e);
      df[s] += wgt; df[e] -= wgt;
    }
  }
  let run = 0;
  for (let x = 0; x < L; x++) { run += df[x]; fc[x] = run; }
  return total;
}

// BP solver: decimation + checkpointed repair DFS. Returns a verified solved
// grid or null. Work is charged to st (deduce = 1, countLineW = 3); st.cap is
// the hard stop for this call.
function solveBP(p, st, caps) {
  const { w: W, h: H } = p;
  const cap = st.cap;
  const gStart8 = st.work;
  const sc = st.scratch;
  const cs = st.wscratch;
  const g = new Int8Array(W * H);
  const trail = [];
  function propagateT(dirtyR, dirtyC) {
    let anyR = dirtyR, anyC = dirtyC;
    for (;;) {
      let moved = false;
      if (anyR) {
        for (let y = 0; y < H; y++) {
          if (!anyR[y]) continue;
          anyR[y] = 0;
          for (let x = 0; x < W; x++) sc.line[x] = g[y * W + x];
          if (++st.work > cap) return 'cap';
          if (!deduce(sc.line.subarray(0, W), p.rows[y], sc.out.subarray(0, W), sc)) return 'contradiction';
          for (let x = 0; x < W; x++) { const o = sc.out[x]; if (o !== sc.line[x]) { const i = y * W + x; g[i] = o; trail.push(i); anyC[x] = 1; moved = true; } }
        }
      }
      if (anyC) {
        for (let x = 0; x < W; x++) {
          if (!anyC[x]) continue;
          anyC[x] = 0;
          for (let y = 0; y < H; y++) sc.line[y] = g[y * W + x];
          if (++st.work > cap) return 'cap';
          if (!deduce(sc.line.subarray(0, H), p.cols[x], sc.out.subarray(0, H), sc)) return 'contradiction';
          for (let y = 0; y < H; y++) { const o = sc.out[y]; if (o !== sc.line[y]) { const i = y * W + x; g[i] = o; trail.push(i); anyR[y] = 1; moved = true; } }
        }
      }
      if (!moved) break;
    }
    for (let i = 0; i < g.length; i++) if (g[i] === U) return 'stuck';
    return 'solved';
  }
  function undo(mark) { while (trail.length > mark) g[trail.pop()] = U; }
  function assignAndPropagate(cell, v) {
    g[cell] = v; trail.push(cell);
    const dr = new Uint8Array(H), dc = new Uint8Array(W);
    dr[(cell / W) | 0] = 1; dc[cell % W] = 1;
    return propagateT(dr, dc);
  }

  const mR = new Float64Array(W * H).fill(0.5);
  const mC = new Float64Array(W * H).fill(0.5);
  const belief = new Float64Array(W * H).fill(0.5);
  const wF = new Float64Array(Math.max(W, H)), wE = new Float64Array(Math.max(W, H));
  const lineA = new Int8Array(Math.max(W, H));
  const clamp01 = (v) => Math.min(0.999, Math.max(0.001, v));
  function factorPass(isRow) {
    const L = isRow ? W : H, N = isRow ? H : W;
    for (let idx = 0; idx < N; idx++) {
      for (let t = 0; t < L; t++) {
        const i = isRow ? idx * W + t : t * W + idx;
        lineA[t] = g[i];
        const incoming = isRow ? mC[i] : mR[i];
        wF[t] = clamp01(incoming); wE[t] = 1 - wF[t];
      }
      st.work += 3;
      if (st.work > cap) return 'cap';
      const tot = countLineW(lineA.subarray(0, L), isRow ? p.rows[idx] : p.cols[idx], wF, wE, cs);
      if (tot === 0) return 'contradiction';
      for (let t = 0; t < L; t++) {
        const i = isRow ? idx * W + t : t * W + idx;
        if (g[i] !== U) continue;
        const margF = cs.fc[t] / tot;
        const incoming = isRow ? mC[i] : mR[i];
        const a = clamp01(margF) / clamp01(incoming);
        const b = clamp01(1 - margF) / clamp01(1 - incoming);
        let msg = a / (a + b);
        const old = isRow ? mR[i] : mC[i];
        const oD = Math.sqrt((msg / (1 - msg)) * (old / (1 - old)));
        msg = oD / (1 + oD);
        if (isRow) mR[i] = msg; else mC[i] = msg;
      }
    }
    return 'ok';
  }
  function runBP(iters) {
    for (let i = 0; i < g.length; i++) {
      if (g[i] !== U) { mR[i] = mC[i] = g[i] === F ? 1 : 0; }
      else if (mR[i] === 0 || mR[i] === 1 || mC[i] === 0 || mC[i] === 1) { mR[i] = 0.5; mC[i] = 0.5; }
    }
    for (let it = 0; it < iters; it++) {
      let s = factorPass(true);
      if (s !== 'ok') return s;
      s = factorPass(false);
      if (s !== 'ok') return s;
    }
    for (let i = 0; i < g.length; i++) {
      if (g[i] !== U) { belief[i] = g[i] === F ? 1 : 0; continue; }
      const a = clamp01(mR[i]) * clamp01(mC[i]);
      const b = clamp01(1 - mR[i]) * clamp01(1 - mC[i]);
      belief[i] = a / (a + b);
    }
    return 'ok';
  }

  // Belief-ordered DFS over the current unknowns (beliefs fixed at entry).
  // scanFrom resumes the candidate scan where the last decision left it
  // (reset to a popped frame's position on backtrack), so a node costs a
  // short walk, not a full rescan of the order array.
  function dfsResidual(nodeCap, workLimit) {
    const order = [];
    for (let i = 0; i < g.length; i++) if (g[i] === U) order.push(i);
    order.sort((a, b) => Math.abs(belief[b] - 0.5) - Math.abs(belief[a] - 0.5));
    const stack = [];
    let nodes = 0;
    let scanFrom = 0;
    for (;;) {
      if (++nodes > nodeCap || st.work > Math.min(cap, workLimit)) return st.work > cap ? 'cap' : 'budget';
      let cell = -1, cellPos = -1;
      for (let q = scanFrom; q < order.length; q++) if (g[order[q]] === U) { cell = order[q]; cellPos = q; break; }
      if (cell === -1 && scanFrom > 0) {
        // Popped frames may have freed cells before scanFrom; verify with one full pass.
        for (let q = 0; q < scanFrom; q++) if (g[order[q]] === U) { cell = order[q]; cellPos = q; break; }
      }
      if (cell === -1) return 'solved';
      scanFrom = cellPos + 1;
      const v = belief[cell] >= 0.5 ? F : E;
      stack.push({ cell, alt: v === F ? E : F, mark: trail.length, pos: cellPos });
      let s = assignAndPropagate(cell, v);
      while (s === 'contradiction') {
        let flipped = false;
        while (stack.length) {
          const top = stack[stack.length - 1];
          undo(top.mark);
          if (top.alt !== null) {
            const av = top.alt; top.alt = null;
            s = assignAndPropagate(top.cell, av);
            scanFrom = top.pos + 1;
            flipped = true;
            break;
          }
          if (top.pos < scanFrom) scanFrom = top.pos;
          stack.pop();
        }
        if (!flipped) return 'exhausted';
      }
      if (s === 'solved') return 'solved';
      if (s === 'cap') return 'cap';
    }
  }

  const TAUS = [0.499, 0.495, 0.49, 0.48, 0.45, 0.4, 0.35, 0.3, 0.2, 0.1, 0.0];
  let status = propagateT(new Uint8Array(H).fill(1), new Uint8Array(W).fill(1));
  let solved = status === 'solved';
  let contra = status === 'contradiction';
  let stall = false;
  const roundMarks = [trail.length];
  let round = 0;
  while (!solved && !contra && !stall && st.work <= cap) {
    // Round 8 (big tier only, caps != null): phase-1 soft cap — decimation
    // rounds that keep "progressing" without solving can burn ~250k on the
    // hardest class (bigx case003: 54 rounds). Every observed phase-1 solve
    // lands <= 176,574 (big case015); the cap sits above it and routes the
    // instance to the restart phase instead of burning the tail's funding.
    if (caps && st.work - gStart8 > caps.phase1Cap) { stall = true; break; }
    round++;
    const bs = runBP(12);
    if (bs === 'cap') break;
    if (bs === 'contradiction') { contra = true; break; }
    let progressed = false;
    roundMarks[round] = trail.length;
    for (const tau of TAUS) {
      const cand = [];
      for (let i = 0; i < g.length; i++) if (g[i] === U && Math.abs(belief[i] - 0.5) >= tau) cand.push(i);
      if (!cand.length) continue;
      cand.sort((a, b) => Math.abs(belief[b] - 0.5) - Math.abs(belief[a] - 0.5));
      for (const cell of cand) {
        if (g[cell] !== U) continue;
        const v = belief[cell] >= 0.5 ? F : E;
        const s = assignAndPropagate(cell, v);
        if (s === 'solved') { solved = true; break; }
        if (s === 'cap') break;
        if (s === 'contradiction') { contra = true; break; }
        progressed = true;
      }
      if (solved || contra || st.work > cap) break;
      if (progressed) break;
    }
    if (!progressed && !solved && !contra) stall = true;
  }
  if (!solved && (contra || stall) && st.work <= cap) {
    // Root restart first (the only guaranteed-clean state), then checkpoints.
    const attempts = [
      { toRound: 0, bpIters: 25, budget: 130000 },
      { toRound: Math.max(0, round - 2), bpIters: 15, budget: 80000 },
      { toRound: Math.max(0, round - 5), bpIters: 15, budget: 80000 },
      { toRound: Math.max(0, round - 10), bpIters: 15, budget: 80000 },
    ];
    // Round 8 (caps != null): every restart attempt is independent (it
    // undoes to a phase-1 checkpoint and re-runs), and the round-7 census
    // showed every restart SOLVE lands <= +29,076 into its own attempt —
    // the six-figure attempt budgets only ever burn on failures. Cap each
    // attempt and the whole phase; the savings fund the tail finisher.
    const phase2Start8 = st.work;
    for (const att of attempts) {
      if (caps && st.work - phase2Start8 > caps.phase2Cap) break;
      undo(roundMarks[att.toRound] ?? 0);
      const startWork = st.work;
      const bs = runBP(att.bpIters);
      if (bs === 'cap') break;
      if (bs === 'contradiction') continue;
      const attBudget = caps ? Math.min(att.budget, caps.attBudgetCap) : att.budget;
      const s = dfsResidual(60000, startWork + attBudget);
      if (s === 'solved') { solved = true; break; }
      if (st.work > cap) break;
    }
  }
  if (!solved) return null;
  return verify(p, g) ? g : null;
}

// ---------------- BP engine v2 (candidate H) ----------------
// Diagnosis that shaped v2 (round 4): G's BP ran only 12 iterations at
// geometric-mean damping, leaving root beliefs at ~83% argmax accuracy on the
// hard density class with an EMPTY >=0.999-confidence bucket; its decimation
// then committed ~1,300 stale-snapshot cells per round, poisoning dozens.
// v2: (1) BP runs to convergence (logit-space damping lambda=0.7, delta-stop)
//     -> root argmax ~0.94, >=0.999 bucket ~1,700 cells at ~99.5% on case001.
//     (2) Decimation fixes small confidence-ordered batches with exact
//     propagation; a contradiction halves the batch, and a size-1 failure
//     FLIPS the cell (forced under the current state) instead of aborting.
//     (3) Beliefs refresh (warm-started BP) as the grid densifies.
//     (4) Deterministic multi-start: a failed attempt restarts from the root
//     with a different fixed configuration (lambda / batch size / ordering).
// Same soundness gate as G: a grid leaves only via propagate-completion +
// verify(). Work-count budgets only; no clock reads; fully deterministic.
function solveBP2(p, st, cfg) {
  const { w: W, h: H } = p;
  const cap = st.cap;
  const sc = st.scratch;
  const cs = st.wscratch;
  const g = new Int8Array(W * H);
  const trail = [];
  let conflictAt = null; // {isRow, idx} of the line whose deduction failed last
  function propagateT(dirtyR, dirtyC) {
    let anyR = dirtyR, anyC = dirtyC;
    for (;;) {
      let moved = false;
      if (anyR) {
        for (let y = 0; y < H; y++) {
          if (!anyR[y]) continue;
          anyR[y] = 0;
          for (let x = 0; x < W; x++) sc.line[x] = g[y * W + x];
          if (++st.work > cap) return 'cap';
          if (!deduce(sc.line.subarray(0, W), p.rows[y], sc.out.subarray(0, W), sc)) { conflictAt = { isRow: true, idx: y }; return 'contradiction'; }
          for (let x = 0; x < W; x++) { const o = sc.out[x]; if (o !== sc.line[x]) { const i = y * W + x; g[i] = o; trail.push(i); anyC[x] = 1; moved = true; } }
        }
      }
      if (anyC) {
        for (let x = 0; x < W; x++) {
          if (!anyC[x]) continue;
          anyC[x] = 0;
          for (let y = 0; y < H; y++) sc.line[y] = g[y * W + x];
          if (++st.work > cap) return 'cap';
          if (!deduce(sc.line.subarray(0, H), p.cols[x], sc.out.subarray(0, H), sc)) { conflictAt = { isRow: false, idx: x }; return 'contradiction'; }
          for (let y = 0; y < H; y++) { const o = sc.out[y]; if (o !== sc.line[y]) { const i = y * W + x; g[i] = o; trail.push(i); anyR[y] = 1; moved = true; } }
        }
      }
      if (!moved) break;
    }
    for (let i = 0; i < g.length; i++) if (g[i] === U) return 'stuck';
    return 'solved';
  }
  function undo(mark) { while (trail.length > mark) g[trail.pop()] = U; }
  function assignAndPropagate(cell, v) {
    g[cell] = v; trail.push(cell);
    const dr = new Uint8Array(H), dc = new Uint8Array(W);
    dr[(cell / W) | 0] = 1; dc[cell % W] = 1;
    return propagateT(dr, dc);
  }

  const mR = new Float64Array(W * H).fill(0.5);
  const mC = new Float64Array(W * H).fill(0.5);
  const belief = new Float64Array(W * H).fill(0.5);
  const prevBelief = new Float64Array(W * H).fill(0.5);
  const wF = new Float64Array(Math.max(W, H)), wE = new Float64Array(Math.max(W, H));
  const lineA = new Int8Array(Math.max(W, H));
  const clamp01 = (v) => Math.min(0.999, Math.max(0.001, v));
  function factorPass(isRow, lambda) {
    const L = isRow ? W : H, N = isRow ? H : W;
    for (let idx = 0; idx < N; idx++) {
      for (let t = 0; t < L; t++) {
        const i = isRow ? idx * W + t : t * W + idx;
        lineA[t] = g[i];
        const incoming = isRow ? mC[i] : mR[i];
        wF[t] = clamp01(incoming); wE[t] = 1 - wF[t];
      }
      st.work += 3;
      if (st.work > cap) return 'cap';
      const tot = countLineW(lineA.subarray(0, L), isRow ? p.rows[idx] : p.cols[idx], wF, wE, cs);
      if (tot === 0) return 'contradiction';
      for (let t = 0; t < L; t++) {
        const i = isRow ? idx * W + t : t * W + idx;
        if (g[i] !== U) continue;
        const margF = cs.fc[t] / tot;
        const incoming = isRow ? mC[i] : mR[i];
        const a = clamp01(margF) / clamp01(incoming);
        const b = clamp01(1 - margF) / clamp01(1 - incoming);
        const raw = a / (a + b);
        const old = isRow ? mR[i] : mC[i];
        const lo = Math.log(raw / (1 - raw)) * lambda + Math.log(old / (1 - old)) * (1 - lambda);
        const msg = 1 / (1 + Math.exp(-lo));
        if (isRow) mR[i] = msg; else mC[i] = msg;
      }
    }
    return 'ok';
  }
  // BP until beliefs settle (max per-iteration belief change < deltaStop) or
  // maxIters is reached. Warm-started: messages persist across calls.
  function runBP2(maxIters, deltaStop, lambda) {
    for (let i = 0; i < g.length; i++) {
      if (g[i] !== U) { mR[i] = mC[i] = g[i] === F ? 1 : 0; }
      else if (mR[i] === 0 || mR[i] === 1 || mC[i] === 0 || mC[i] === 1) { mR[i] = 0.5; mC[i] = 0.5; }
    }
    prevBelief.set(belief);
    for (let it = 0; it < maxIters; it++) {
      let s = factorPass(true, lambda);
      if (s !== 'ok') return s;
      s = factorPass(false, lambda);
      if (s !== 'ok') return s;
      let delta = 0;
      for (let i = 0; i < g.length; i++) {
        if (g[i] !== U) { belief[i] = g[i] === F ? 1 : 0; continue; }
        const a = clamp01(mR[i]) * clamp01(mC[i]);
        const b = clamp01(1 - mR[i]) * clamp01(1 - mC[i]);
        belief[i] = a / (a + b);
        const d = Math.abs(belief[i] - prevBelief[i]);
        if (d > delta) delta = d;
      }
      prevBelief.set(belief);
      if (delta < deltaStop) return 'ok';
    }
    return 'ok';
  }

  const rootStatus = propagateT(new Uint8Array(H).fill(1), new Uint8Array(W).fill(1));
  if (rootStatus === 'solved') return verify(p, g) ? g : null;
  if (rootStatus !== 'stuck') return null;
  const rootMark = trail.length;

  // One decimation attempt under cfgA; work bounded by its slice (and cap).
  // Fixes are applied one cell at a time in BP-confidence order. A fix that
  // contradicts is immediately FLIPPED (forced under the current state); if
  // the flip also contradicts, the state itself is poisoned and repairFlip
  // unwinds the trail to the least-confident unflipped fix on the log and
  // inverts it. fixLog mirrors exactly the direct fixes in the trail.
  function attempt(cfgA) {
    const sliceEnd = Math.min(cap, st.work + cfgA.slice);
    undo(rootMark);
    for (let i = 0; i < g.length; i++) { mR[i] = 0.5; mC[i] = 0.5; belief[i] = 0.5; }
    let bs = runBP2(cfgA.bpIters, 0.015, cfgA.lambda);
    if (bs === 'cap') return 'cap';
    if (st.work > sliceEnd) return 'fail';
    if (bs === 'contradiction') return 'fail';
    let sinceBP = 0; // fixes since the last BP run (beliefs fresh at entry)
    let needOrder = true;
    let flips = 0, repairs = 0;
    const order = [];
    const fixLog = []; // {cell, val, conf, mark, flipped}
    const conflictLines = []; // recent {isRow, idx} where contradictions surfaced
    function inConflict(cell) {
      const cy = (cell / W) | 0, cx = cell % W;
      for (const cl of conflictLines) if (cl.isRow ? cl.idx === cy : cl.idx === cx) return true;
      return false;
    }
    function repairFlip() {
      for (;;) {
        if (repairs >= cfgA.maxRepairs) return 'none';
        // Least-confident unflipped fix among those touching a conflict line;
        // if none touch one, the least-confident unflipped fix overall.
        // Ties broken toward the most recent.
        let bi = -1;
        for (let i = 0; i < fixLog.length; i++) {
          if (fixLog[i].flipped || !inConflict(fixLog[i].cell)) continue;
          if (bi === -1 || fixLog[i].conf <= fixLog[bi].conf) bi = i;
        }
        if (bi === -1) {
          for (let i = 0; i < fixLog.length; i++) {
            if (fixLog[i].flipped) continue;
            if (bi === -1 || fixLog[i].conf <= fixLog[bi].conf) bi = i;
          }
        }
        if (bi === -1) return 'none';
        const e = fixLog[bi];
        undo(e.mark);
        fixLog.length = bi;
        repairs++;
        const s = assignAndPropagate(e.cell, e.val === F ? E : F);
        if (s === 'cap') return 'cap';
        if (s === 'contradiction') continue; // pre-e state inconsistent too: unwind further
        fixLog.push({ cell: e.cell, val: e.val === F ? E : F, conf: e.conf, mark: e.mark, flipped: true });
        return 'ok';
      }
    }
    // DFS finisher: chronological backtracking whose decision stack is the
    // decimation's own fixLog (pre-loaded) — the first descent IS the greedy
    // trajectory, so no descent work is wasted, and backtracking can undo
    // decimation decisions in reverse order, flipping any whose alt is
    // untried. Runs when decimation stalls (repairs/flips exhausted or the
    // slice ends) while a consistent frontier state is on the trail.
    let dfsUsed = false;
    function dfsFinish(budget) {
      const endWork = Math.min(cap, st.work + budget);
      // Static belief order for forward picks (beliefs do not change during
      // the finisher); a moving pointer keeps forward picks O(1) amortized
      // instead of rescanning the whole grid per node.
      const order = [];
      for (let q = 0; q < g.length; q++) if (g[q] === U) order.push(q);
      order.sort((a, b) => Math.abs(belief[b] - 0.5) - Math.abs(belief[a] - 0.5) || a - b);
      let scanFrom = 0;
      let nodes = 0;
      for (;;) {
        if (++nodes > 400000 || st.work > endWork) return st.work > cap ? 'cap' : 'fail';
        let cell = -1, cellPos = -1;
        for (let q = scanFrom; q < order.length; q++) if (g[order[q]] === U) { cell = order[q]; cellPos = q; break; }
        if (cell === -1 && scanFrom > 0) {
          for (let q = 0; q < scanFrom; q++) if (g[order[q]] === U) { cell = order[q]; cellPos = q; break; }
        }
        if (cell === -1) return 'solved-state';
        scanFrom = cellPos + 1;
        const v = belief[cell] >= 0.5 ? F : E;
        const mark = trail.length;
        fixLog.push({ cell, val: v, conf: Math.abs(belief[cell] - 0.5), mark, flipped: false });
        let s = assignAndPropagate(cell, v);
        if (s === 'solved') return 'solved-state';
        if (s === 'cap') return 'cap';
        while (s === 'contradiction') {
          let resumed = false;
          while (fixLog.length) {
            const e = fixLog[fixLog.length - 1];
            undo(e.mark);
            fixLog.length--;
            if (!e.flipped) {
              const alt = e.val === F ? E : F;
              fixLog.push({ cell: e.cell, val: alt, conf: e.conf, mark: e.mark, flipped: true });
              s = assignAndPropagate(e.cell, alt);
              const ep = order.indexOf(e.cell);
              if (ep !== -1) scanFrom = ep + 1;
              resumed = true;
              break;
            }
          }
          if (!resumed) return 'fail';
          if (s === 'solved') return 'solved-state';
          if (s === 'cap') return 'cap';
        }
      }
    }
    function finishHere() {
      if (dfsUsed || !(cfgA.dfsSlice > 0)) return 'fail';
      dfsUsed = true;
      return dfsFinish(cfgA.dfsSlice);
    }
    for (;;) {
      if (st.work > sliceEnd) { if (st.work > cap) return 'cap'; return finishHere(); }
      if (sinceBP >= cfgA.refreshEvery) {
        bs = runBP2(6, 0.025, cfgA.lambda);
        if (bs === 'cap') return 'cap';
        if (st.work > sliceEnd) return st.work > cap ? 'cap' : 'fail';
        if (bs === 'contradiction') return 'fail';
        sinceBP = 0;
        needOrder = true;
      }
      if (needOrder) {
        order.length = 0;
        for (let i = 0; i < g.length; i++) if (g[i] === U) order.push(i);
        if (!order.length) return 'solved-state';
        const dir = cfgA.tieDesc ? -1 : 1;
        order.sort((a, b) => (Math.abs(belief[b] - 0.5) - Math.abs(belief[a] - 0.5)) || dir * (a - b));
        if (cfgA.shuffleSeed) {
          // Deterministic banded shuffle: permute within consecutive bands
          // of the confidence order — coarse priority kept, trajectory new.
          let s = cfgA.shuffleSeed >>> 0;
          const rnd = () => { s = (s + 0x6d2b79f5) | 0; let t = Math.imul(s ^ (s >>> 15), 1 | s); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
          const band = cfgA.band || 64;
          for (let lo = 0; lo < order.length; lo += band) {
            const hi = Math.min(order.length, lo + band);
            for (let q = hi - 1; q > lo; q--) { const r = lo + Math.floor(rnd() * (q - lo + 1)); const tmp = order[q]; order[q] = order[r]; order[r] = tmp; }
          }
        }
        needOrder = false;
      }
      // Next still-unknown cell in confidence order.
      let cell = -1;
      for (let q = 0; q < order.length; q++) if (g[order[q]] === U) { cell = order[q]; break; }
      if (cell === -1) { needOrder = true; continue; }
      const conf = Math.abs(belief[cell] - 0.5);
      const v = belief[cell] >= 0.5 ? F : E;
      const mark = trail.length;
      const s = assignAndPropagate(cell, v);
      sinceBP++;
      if (s === 'solved') return 'solved-state';
      if (s === 'cap') return 'cap';
      if (s === 'contradiction') {
        if (conflictAt) { conflictLines.push(conflictAt); if (conflictLines.length > 6) conflictLines.shift(); }
        undo(mark);
        if (++flips > cfgA.maxFlips) return finishHere();
        const s2 = assignAndPropagate(cell, v === F ? E : F);
        if (s2 === 'solved') return 'solved-state';
        if (s2 === 'cap') return 'cap';
        if (s2 === 'contradiction') {
          if (conflictAt) { conflictLines.push(conflictAt); if (conflictLines.length > 6) conflictLines.shift(); }
          undo(mark);
          const r = repairFlip();
          if (r === 'cap') return 'cap';
          if (r === 'none') return finishHere();
        } else {
          fixLog.push({ cell, val: v === F ? E : F, conf, mark, flipped: true });
        }
        sinceBP = 1 << 30; // beliefs are stale after any flip: refresh
        continue;
      }
      fixLog.push({ cell, val: v, conf, mark, flipped: false });
    }
  }

  // DFS attempt: converged BP once, then belief-ordered chronological DFS
  // over the order array (G's dfsResidual shape) with static beliefs.
  function attemptDFS(cfgA) {
    const sliceEnd = Math.min(cap, st.work + cfgA.slice);
    undo(rootMark);
    for (let i = 0; i < g.length; i++) { mR[i] = 0.5; mC[i] = 0.5; belief[i] = 0.5; }
    const bs = runBP2(cfgA.bpIters, 0.015, cfgA.lambda);
    if (bs === 'cap') return 'cap';
    if (bs === 'contradiction' || st.work > sliceEnd) return 'fail';
    const order = [];
    for (let i = 0; i < g.length; i++) if (g[i] === U) order.push(i);
    order.sort((a, b) => Math.abs(belief[b] - 0.5) - Math.abs(belief[a] - 0.5) || a - b);
    const stack = [];
    let nodes = 0;
    let scanFrom = 0;
    for (;;) {
      if (++nodes > 200000 || st.work > sliceEnd) return st.work > cap ? 'cap' : 'fail';
      let cell = -1, cellPos = -1;
      for (let q = scanFrom; q < order.length; q++) if (g[order[q]] === U) { cell = order[q]; cellPos = q; break; }
      if (cell === -1 && scanFrom > 0) {
        for (let q = 0; q < scanFrom; q++) if (g[order[q]] === U) { cell = order[q]; cellPos = q; break; }
      }
      if (cell === -1) return 'solved-state';
      scanFrom = cellPos + 1;
      const v = belief[cell] >= 0.5 ? F : E;
      stack.push({ cell, alt: v === F ? E : F, mark: trail.length, pos: cellPos });
      let s = assignAndPropagate(cell, v);
      while (s === 'contradiction') {
        let flipped = false;
        while (stack.length) {
          const top = stack[stack.length - 1];
          undo(top.mark);
          if (top.alt !== null) {
            const av = top.alt; top.alt = null;
            s = assignAndPropagate(top.cell, av);
            scanFrom = top.pos + 1;
            flipped = true;
            break;
          }
          if (top.pos < scanFrom) scanFrom = top.pos;
          stack.pop();
        }
        if (!flipped) return 'fail';
      }
      if (s === 'solved') return 'solved-state';
      if (s === 'cap') return 'cap';
    }
  }

  for (const cfgA of cfg.attempts) {
    const r = cfgA.mode === 'dfs' ? attemptDFS(cfgA) : attempt(cfgA);
    if (r === 'solved-state') return verify(p, g) ? g : null;
    if (r === 'cap' || st.work > cap) return null;
  }
  return null;
}

// ---------------- BP engine v3 (candidate H): sound frontier + DFS -------
// Probe-gated decimation: a BP-suggested value is committed ONLY when the
// opposite value provably contradicts (probe = assign alt on a copy and
// propagate). Committed fixes are therefore sound deductions, so the
// frontier state is guaranteed consistent — unlike raw decimation, whose
// ~1.5% wrong commits poisoned the hardest cases beyond repair. Cells whose
// alt survives probing are genuine choices, left to a belief-ordered DFS
// whose root state is the sound frontier. If probing stalls early (yield
// too low), the function returns null cheaply and the caller falls back.
function solveBP3(p, st, cfg) {
  const { w: W, h: H } = p;
  const cap = st.cap;
  const sc = st.scratch;
  const cs = st.wscratch;
  const sliceEnd = Math.min(cap, st.work + cfg.slice);
  const g = new Int8Array(W * H);
  const trail = [];
  let conflictAt = null;
  function propagateT(dirtyR, dirtyC) {
    let anyR = dirtyR, anyC = dirtyC;
    for (;;) {
      let moved = false;
      if (anyR) {
        for (let y = 0; y < H; y++) {
          if (!anyR[y]) continue;
          anyR[y] = 0;
          for (let x = 0; x < W; x++) sc.line[x] = g[y * W + x];
          if (++st.work > cap) return 'cap';
          if (!deduce(sc.line.subarray(0, W), p.rows[y], sc.out.subarray(0, W), sc)) { conflictAt = { isRow: true, idx: y }; return 'contradiction'; }
          for (let x = 0; x < W; x++) { const o = sc.out[x]; if (o !== sc.line[x]) { const i = y * W + x; g[i] = o; trail.push(i); anyC[x] = 1; moved = true; } }
        }
      }
      if (anyC) {
        for (let x = 0; x < W; x++) {
          if (!anyC[x]) continue;
          anyC[x] = 0;
          for (let y = 0; y < H; y++) sc.line[y] = g[y * W + x];
          if (++st.work > cap) return 'cap';
          if (!deduce(sc.line.subarray(0, H), p.cols[x], sc.out.subarray(0, H), sc)) { conflictAt = { isRow: false, idx: x }; return 'contradiction'; }
          for (let y = 0; y < H; y++) { const o = sc.out[y]; if (o !== sc.line[y]) { const i = y * W + x; g[i] = o; trail.push(i); anyR[y] = 1; moved = true; } }
        }
      }
      if (!moved) break;
    }
    for (let i = 0; i < g.length; i++) if (g[i] === U) return 'stuck';
    return 'solved';
  }
  function assignAndPropagate(cell, v) {
    g[cell] = v; trail.push(cell);
    const dr = new Uint8Array(H), dc = new Uint8Array(W);
    dr[(cell / W) | 0] = 1; dc[cell % W] = 1;
    return propagateT(dr, dc);
  }
  const mR = new Float64Array(W * H).fill(0.5);
  const mC = new Float64Array(W * H).fill(0.5);
  const belief = new Float64Array(W * H).fill(0.5);
  const prevBelief = new Float64Array(W * H).fill(0.5);
  const wF = new Float64Array(Math.max(W, H)), wE = new Float64Array(Math.max(W, H));
  const lineA = new Int8Array(Math.max(W, H));
  const clamp01 = (v) => Math.min(0.999, Math.max(0.001, v));
  function factorPass(isRow) {
    const L = isRow ? W : H, N = isRow ? H : W;
    for (let idx = 0; idx < N; idx++) {
      for (let t = 0; t < L; t++) {
        const i = isRow ? idx * W + t : t * W + idx;
        lineA[t] = g[i];
        const incoming = isRow ? mC[i] : mR[i];
        wF[t] = clamp01(incoming); wE[t] = 1 - wF[t];
      }
      st.work += 3;
      if (st.work > cap) return 'cap';
      const tot = countLineW(lineA.subarray(0, L), isRow ? p.rows[idx] : p.cols[idx], wF, wE, cs);
      if (tot === 0) return 'contradiction';
      for (let t = 0; t < L; t++) {
        const i = isRow ? idx * W + t : t * W + idx;
        if (g[i] !== U) continue;
        const margF = cs.fc[t] / tot;
        const incoming = isRow ? mC[i] : mR[i];
        const a = clamp01(margF) / clamp01(incoming);
        const b = clamp01(1 - margF) / clamp01(1 - incoming);
        const raw = a / (a + b);
        const old = isRow ? mR[i] : mC[i];
        const lo = Math.log(raw / (1 - raw)) * cfg.lambda + Math.log(old / (1 - old)) * (1 - cfg.lambda);
        const msg = 1 / (1 + Math.exp(-lo));
        if (isRow) mR[i] = msg; else mC[i] = msg;
      }
    }
    return 'ok';
  }
  function runBP(maxIters, deltaStop) {
    for (let i = 0; i < g.length; i++) {
      if (g[i] !== U) { mR[i] = mC[i] = g[i] === F ? 1 : 0; }
      else if (mR[i] === 0 || mR[i] === 1 || mC[i] === 0 || mC[i] === 1) { mR[i] = 0.5; mC[i] = 0.5; }
    }
    prevBelief.set(belief);
    for (let it = 0; it < maxIters; it++) {
      let s = factorPass(true);
      if (s !== 'ok') return s;
      s = factorPass(false);
      if (s !== 'ok') return s;
      let delta = 0;
      for (let i = 0; i < g.length; i++) {
        if (g[i] !== U) { belief[i] = g[i] === F ? 1 : 0; continue; }
        const a = clamp01(mR[i]) * clamp01(mC[i]);
        const b = clamp01(1 - mR[i]) * clamp01(1 - mC[i]);
        belief[i] = a / (a + b);
        const d = Math.abs(belief[i] - prevBelief[i]);
        if (d > delta) delta = d;
      }
      prevBelief.set(belief);
      if (delta < deltaStop) return 'ok';
    }
    return 'ok';
  }

  const rootStatus = propagateT(new Uint8Array(H).fill(1), new Uint8Array(W).fill(1));
  if (rootStatus === 'solved') return verify(p, g) ? g : null;
  if (rootStatus !== 'stuck') return null;
  let bs = runBP(cfg.bpIters, 0.015);
  if (bs === 'cap') return null;
  if (bs === 'contradiction') return null;

  // Probe-gated commits. A probe runs plain propagate() on a grid copy, so
  // it needs st.work charged but must not touch the trail grid.
  const probeSt = { scratch: sc, wscratch: cs, work: 0, cap: 0, probeShare: 0 };
  let totalCommits = 0;
  for (let pass = 0; pass < cfg.maxPasses; pass++) {
    if (st.work > sliceEnd) return null;
    const cand = [];
    for (let i = 0; i < g.length; i++) if (g[i] === U && Math.abs(belief[i] - 0.5) >= cfg.confMin) cand.push(i);
    cand.sort((a, b) => Math.abs(belief[b] - 0.5) - Math.abs(belief[a] - 0.5) || a - b);
    let commits = 0, probes = 0;
    for (const cell of cand) {
      if (g[cell] !== U) continue;
      if (probes >= cfg.maxProbesPerPass || st.work > sliceEnd) break;
      const v = belief[cell] >= 0.5 ? F : E;
      const alt = v === F ? E : F;
      const g2 = Int8Array.from(g);
      g2[cell] = alt;
      const dr = new Uint8Array(H), dc = new Uint8Array(W);
      dr[(cell / W) | 0] = 1; dc[cell % W] = 1;
      probeSt.work = st.work; probeSt.cap = Math.min(cap, sliceEnd);
      const ps = propagate(p, g2, probeSt, dr, dc);
      st.work = probeSt.work;
      probes++;
      if (ps === 'solved') { if (verify(p, g2)) return g2; }
      if (st.work > cap) return null;
      if (ps === 'contradiction') {
        const s = assignAndPropagate(cell, v);
        commits++; totalCommits++;
        if (s === 'solved') return verify(p, g) ? g : null;
        if (s === 'cap') return null;
        if (s === 'contradiction') return null; // cannot happen if state was sound
      }
    }
    if (!commits) break;
    // Beliefs conditioned on the denser grid sharpen the next pass.
    bs = runBP(cfg.refreshIters, 0.02);
    if (bs === 'cap') return null;
    if (bs === 'contradiction') return null;
  }
  if (totalCommits < cfg.minCommits) return null; // probing unproductive here

  // DFS over the remaining choices from the sound frontier state.
  const order = [];
  for (let i = 0; i < g.length; i++) if (g[i] === U) order.push(i);
  if (!order.length) return verify(p, g) ? g : null;
  order.sort((a, b) => Math.abs(belief[b] - 0.5) - Math.abs(belief[a] - 0.5) || a - b);
  const stack = [];
  let nodes = 0;
  let scanFrom = 0;
  function undo(mark) { while (trail.length > mark) g[trail.pop()] = U; }
  for (;;) {
    if (++nodes > 300000 || st.work > sliceEnd) return null;
    let cell = -1, cellPos = -1;
    for (let q = scanFrom; q < order.length; q++) if (g[order[q]] === U) { cell = order[q]; cellPos = q; break; }
    if (cell === -1 && scanFrom > 0) {
      for (let q = 0; q < scanFrom; q++) if (g[order[q]] === U) { cell = order[q]; cellPos = q; break; }
    }
    if (cell === -1) return verify(p, g) ? g : null;
    scanFrom = cellPos + 1;
    const v = belief[cell] >= 0.5 ? F : E;
    stack.push({ cell, alt: v === F ? E : F, mark: trail.length, pos: cellPos });
    let s = assignAndPropagate(cell, v);
    while (s === 'contradiction') {
      let flipped = false;
      while (stack.length) {
        const top = stack[stack.length - 1];
        undo(top.mark);
        if (top.alt !== null) {
          const av = top.alt; top.alt = null;
          s = assignAndPropagate(top.cell, av);
          scanFrom = top.pos + 1;
          flipped = true;
          break;
        }
        if (top.pos < scanFrom) scanFrom = top.pos;
        stack.pop();
      }
      if (!flipped) return null; // frontier was sound: this means a bug or cap interplay; bail to fallbacks
    }
    if (s === 'solved') return verify(p, g) ? g : null;
    if (s === 'cap') return null;
  }
}

const BP3_BIG = { lambda: 0.7, bpIters: 45, refreshIters: 14, confMin: 0.30, maxProbesPerPass: 500, maxPasses: 8, minCommits: 40, slice: 170000 };
const BP3_MID = { lambda: 0.7, bpIters: 90, refreshIters: 14, confMin: 0.30, maxProbesPerPass: 300, maxPasses: 8, minCommits: 25, slice: 35000 };

// Attempt configurations for the big tier: converged BP + cautious batches
// first; variations change damping, batch size and tie order deterministically.
const BP2_BIG = {
  attempts: [
    { mode: 'decim', lambda: 0.7, bpIters: 130, refreshEvery: 500, maxFlips: 300, maxRepairs: 80, tieDesc: false, slice: 100000, dfsSlice: 40000 },
    { mode: 'decim', lambda: 0.85, bpIters: 100, refreshEvery: 500, maxFlips: 300, maxRepairs: 80, tieDesc: false, slice: 50000, dfsSlice: 20000 },
  ],
};
const BP2_MID = {
  attempts: [
    { mode: 'decim', lambda: 0.7, bpIters: 45, refreshEvery: 400, maxFlips: 200, maxRepairs: 40, tieDesc: false, slice: 45000 },
  ],
};
function solve(p, st) {
  const tier = tierOf(p.w * p.h);
  if (tier.bpCap > 0) {
    const tierCap = st.cap;
    st.cap = Math.min(tierCap, st.work + tier.bpCap);
    // Candidate H: probe-gated sound frontier + DFS (v3) first, then the
    // cautious-decimation engine (v2), then G's original engine with
    // whatever BP budget remains. All share st.work/st.cap, so the tier
    // cap bounds the total no matter which engine finishes the puzzle.
    const big = tier.probeShare === 0;
    let g = big ? null : solveBP3(p, st, BP3_MID);
    if (!g && st.work <= st.cap) g = solveBP2(p, st, big ? BP2_BIG : BP2_MID);
    if (!g && big && st.work <= st.cap) {
      // Candidate K (round 8) big-tier tail architecture. Funding: G' runs
      // with per-attempt caps (BP8_CAPS) under a cumulative ceiling
      // (G8_CUM_CEIL) — the round-8 census shows every G-dependent solve
      // survives those caps (attempt solves land <= +29,076 into their
      // attempt; the rest of G's six-figure budgets only burn on failure),
      // and the multi-frontier core lane independently covers the other
      // G solves (case015/003/001x/023x). The ceiling reserves >= 170k of
      // the tier cap for the tail: multi-frontier core selection first,
      // then a bounded deterministic LNS walk with whatever remains.
      const savedCap = st.cap;
      st.cap = Math.min(savedCap, G8_CUM_CEIL);
      g = solveBP(p, st, BP8_CAPS);
      st.cap = savedCap;
      if (!g && st.work <= st.cap) {
        const tg = solveTail(p, st, st.log8 ? { ...TAIL8, log: st.log8 } : TAIL8);
        if (tg) return tg;
      }
      if (!g && st.work <= st.cap && st.cap - st.work >= 150000) {
        // The walk is a luxury finisher: it converted nothing in-pipeline
        // at the ~90-110k slices the ceiling-bound paths left it, and its
        // BP-refresh-heavy iterations are the most wall-expensive work in
        // the engine per unit. It fires only on paths with genuine slack
        // (>= 150k remaining), never on the deep-failure paths that set
        // the stress wall.
        const rem = st.cap - st.work;
        const wg = solveLNS(p, st, {
          slice: rem, bpIters: 130, lambdaSet: [0.7, 0.85, 0.6], batch: 220,
          refreshIters: 8, maxIter: 50, dfsResidual: 320, dfsSlice: 30000,
          probePerIter: 0, plateauLimit: 7, shuffle: true, seedSalt: 555,
          finalDFS: Math.min(45000, Math.floor(rem * 0.4)), finalDFSResidual: 900,
          ladder: false, repair: false, walkCore: true, coreConf: 0.49,
          log: st.log8 || (() => {}),
        });
        if (wg) return wg;
      }
      st.cap = tierCap;
      if (g) return g;
      return null; // big tier: no F fallback
    }
    // Round 9 (candidate L), mid tier only (the big tier returned above):
    // G runs under a cumulative ceiling so the mid core-tail always gets
    // its window. Round-9 census: the only G-dependent mid solve on the
    // corpus lands at cumulative 114,940 (case025); every other mid solve
    // is BP3/BP2. The tail is the round-8 core lane at lambda 0.6/90,
    // which solves the BP2/G-resistant mid class (corpus case008 at
    // ~36k isolated total). Tier cap (190k) and the set pool are
    // unchanged; only the intra-tier split moved (F's reserve 50k->15k;
    // F-after-BP has zero measured mid solves).
    if (!g && !big && st.work <= st.cap) {
      const savedCapM = st.cap;
      st.cap = Math.min(savedCapM, G_MID_CEIL);
      g = solveBP(p, st);
      st.cap = savedCapM;
    }
    if (!g && !big && st.work <= st.cap) {
      const tg = solveTail(p, st, TAIL_MID);
      if (tg) return tg;
    }
    st.cap = tierCap;
    if (g) return g;
    if (tier.probeShare === 0) return null; // big tier: no F fallback
    if (st.work > st.cap) return null;
  }
  return solveF(p, st);
}



// ---------------- Round 6: LNS over BP beliefs (candidate J) ----------------
// Rounds 3-5 diagnosis: every method that COMMITS a BP frontier inherits its
// ~0.5% correlated errors; the frontier is jointly unsatisfiable and no
// localization signal can find the culprits. LNS never treats a frontier as
// final: it keeps a consistent decimation state (fixLog of direct decisions
// with trail marks), DESTROYS a subset of decisions (spatial block / suffix /
// low-confidence / fail-zone), rebuilds the state by replaying the survivors,
// refreshes BP conditioned on the denser surviving grid, and re-decimates.
// A cell decided early in an empty neighbourhood gets re-decided late, when
// its surroundings are fixed and constraining — the order effect plain
// multi-start (fresh root each time) cannot exploit. Acceptance is by
// residual unknowns; the best state is snapshotted and restored when the
// walk wanders. Deterministic: one seeded RNG derived from the puzzle text;
// budgets are work counts only; a grid leaves only via propagate-completion
// + verify(), exactly like the other engines.
function mulberry32r6(a) {
  return function () {
    a |= 0; a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function solveLNS(p, st, cfg) {
  const { w: W, h: H } = p;
  const cap = st.cap;
  const sc = st.scratch;
  const cs = st.wscratch;
  const sliceEndHard = Math.min(cap, st.work + cfg.slice);
  let sliceEnd = Math.min(cap, st.work + Math.max(0, cfg.slice - (cfg.finalDFS || 0)));
  const log = cfg.log || (() => {});
  const g = new Int8Array(W * H);
  const trail = [];
  // When non-null, propagateT records every line whose deduce fails and
  // dfsDyn records its branch cells — the conflict neighborhood used by
  // conflictRepair to choose which frontier decisions to destroy.
  let sink = null;
  function propagateT(dirtyR, dirtyC) {
    let anyR = dirtyR, anyC = dirtyC;
    for (;;) {
      let moved = false;
      if (anyR) {
        for (let y = 0; y < H; y++) {
          if (!anyR[y]) continue;
          anyR[y] = 0;
          for (let x = 0; x < W; x++) sc.line[x] = g[y * W + x];
          if (++st.work > cap) return 'cap';
          if (!deduce(sc.line.subarray(0, W), p.rows[y], sc.out.subarray(0, W), sc)) { if (sink) sink.rows.add(y); return 'contradiction'; }
          for (let x = 0; x < W; x++) { const o = sc.out[x]; if (o !== sc.line[x]) { const i = y * W + x; g[i] = o; trail.push(i); anyC[x] = 1; moved = true; } }
        }
      }
      if (anyC) {
        for (let x = 0; x < W; x++) {
          if (!anyC[x]) continue;
          anyC[x] = 0;
          for (let y = 0; y < H; y++) sc.line[y] = g[y * W + x];
          if (++st.work > cap) return 'cap';
          if (!deduce(sc.line.subarray(0, H), p.cols[x], sc.out.subarray(0, H), sc)) { if (sink) sink.cols.add(x); return 'contradiction'; }
          for (let y = 0; y < H; y++) { const o = sc.out[y]; if (o !== sc.line[y]) { const i = y * W + x; g[i] = o; trail.push(i); anyR[y] = 1; moved = true; } }
        }
      }
      if (!moved) break;
    }
    for (let i = 0; i < g.length; i++) if (g[i] === U) return 'stuck';
    return 'solved';
  }
  function undo(mark) { while (trail.length > mark) g[trail.pop()] = U; }
  function assignAndPropagate(cell, v) {
    g[cell] = v; trail.push(cell);
    const dr = new Uint8Array(H), dc = new Uint8Array(W);
    dr[(cell / W) | 0] = 1; dc[cell % W] = 1;
    return propagateT(dr, dc);
  }

  const mR = new Float64Array(W * H).fill(0.5);
  const mC = new Float64Array(W * H).fill(0.5);
  const belief = new Float64Array(W * H).fill(0.5);
  const prevBelief = new Float64Array(W * H).fill(0.5);
  const wF = new Float64Array(Math.max(W, H)), wE = new Float64Array(Math.max(W, H));
  const lineA = new Int8Array(Math.max(W, H));
  const clamp01 = (v) => Math.min(0.999, Math.max(0.001, v));
  function factorPass(isRow, lambda) {
    const L = isRow ? W : H, N = isRow ? H : W;
    for (let idx = 0; idx < N; idx++) {
      for (let t = 0; t < L; t++) {
        const i = isRow ? idx * W + t : t * W + idx;
        lineA[t] = g[i];
        const incoming = isRow ? mC[i] : mR[i];
        wF[t] = clamp01(incoming); wE[t] = 1 - wF[t];
      }
      st.work += 3;
      if (st.work > cap) return 'cap';
      const tot = countLineW(lineA.subarray(0, L), isRow ? p.rows[idx] : p.cols[idx], wF, wE, cs);
      if (tot === 0) return 'contradiction';
      for (let t = 0; t < L; t++) {
        const i = isRow ? idx * W + t : t * W + idx;
        if (g[i] !== U) continue;
        const margF = cs.fc[t] / tot;
        const incoming = isRow ? mC[i] : mR[i];
        const a = clamp01(margF) / clamp01(incoming);
        const b = clamp01(1 - margF) / clamp01(1 - incoming);
        const raw = a / (a + b);
        const old = isRow ? mR[i] : mC[i];
        const lo = Math.log(raw / (1 - raw)) * lambda + Math.log(old / (1 - old)) * (1 - lambda);
        const msg = 1 / (1 + Math.exp(-lo));
        if (isRow) mR[i] = msg; else mC[i] = msg;
      }
    }
    return 'ok';
  }
  function runBP2(maxIters, deltaStop, lambda) {
    for (let i = 0; i < g.length; i++) {
      if (g[i] !== U) { mR[i] = mC[i] = g[i] === F ? 1 : 0; }
      else if (mR[i] === 0 || mR[i] === 1 || mC[i] === 0 || mC[i] === 1) { mR[i] = 0.5; mC[i] = 0.5; }
    }
    prevBelief.set(belief);
    for (let it = 0; it < maxIters; it++) {
      let s = factorPass(true, lambda);
      if (s !== 'ok') return s;
      s = factorPass(false, lambda);
      if (s !== 'ok') return s;
      let delta = 0;
      for (let i = 0; i < g.length; i++) {
        if (g[i] !== U) { belief[i] = g[i] === F ? 1 : 0; continue; }
        const a = clamp01(mR[i]) * clamp01(mC[i]);
        const b = clamp01(1 - mR[i]) * clamp01(1 - mC[i]);
        belief[i] = a / (a + b);
        const d = Math.abs(belief[i] - prevBelief[i]);
        if (d > delta) delta = d;
      }
      prevBelief.set(belief);
      if (delta < deltaStop) return 'ok';
    }
    return 'ok';
  }

  // Deterministic per-puzzle seed from the clue text.
  let seed = (Math.imul(W, 1000003) ^ Math.imul(H, 999983)) >>> 0;
  for (let y = 0; y < H; y++) for (const c of p.rows[y]) seed = Math.imul(seed ^ (c + 11), 2654435761) >>> 0;
  for (let x = 0; x < W; x++) for (const c of p.cols[x]) seed = Math.imul(seed ^ (c + 77), 2654435761) >>> 0;
  const rng = mulberry32r6((seed ^ (cfg.seedSalt || 0)) >>> 0);

  const rootStatus = propagateT(new Uint8Array(H).fill(1), new Uint8Array(W).fill(1));
  if (rootStatus === 'solved') return verify(p, g) ? g : null;
  if (rootStatus !== 'stuck') return null;
  const rootMark = trail.length;

  let fixLog = []; // {cell, val, conf, mark, flipped}
  function countU() { let n = 0; for (let i = 0; i < g.length; i++) if (g[i] === U) n++; return n; }

  // Replay a decision list from the root state, rebuilding fixLog + marks.
  // A survivor whose cell propagation already fixed to the opposite value,
  // or whose assignment contradicts, is dropped (repair re-decides it).
  function replay(decisions) {
    undo(rootMark);
    fixLog = [];
    for (const e of decisions) {
      if (st.work > sliceEnd) return 'cap';
      if (g[e.cell] !== U) {
        if (g[e.cell] === e.val) continue; // re-derived by earlier survivors
        continue; // refuted by the surviving subset: drop it
      }
      const mark = trail.length;
      const s = assignAndPropagate(e.cell, e.val);
      if (s === 'cap') return 'cap';
      if (s === 'contradiction') { undo(mark); continue; }
      fixLog.push({ cell: e.cell, val: e.val, conf: e.conf, mark, flipped: e.flipped });
      if (s === 'solved') return 'solved';
    }
    return 'ok';
  }

  // Destroy the given fixLog indices: undo to the earliest destroyed mark,
  // then replay the survivors in original order.
  function destroy(indexSet) {
    if (!indexSet.size || !fixLog.length) return 'ok';
    let minPos = Infinity;
    for (const i of indexSet) if (i < minPos) minPos = i;
    if (minPos === Infinity) return 'ok';
    const survivors = [];
    for (let i = 0; i < fixLog.length; i++) if (!indexSet.has(i)) survivors.push(fixLog[i]);
    return replay(survivors);
  }

  // Decimate the current state's unknowns in BP-confidence order, batch by
  // batch with BP refreshes. A fix that contradicts is flipped (forced);
  // a double contradiction means an earlier decision is wrong: stop with
  // 'poisoned', keeping the consistent pre-failure state and naming the cell.
  function decimL(lambda, bpIters) {
    let bs = runBP2(bpIters, 0.015, lambda);
    if (bs === 'cap') return { status: 'cap', unknowns: countU() };
    if (bs === 'contradiction') return { status: 'poisoned', unknowns: countU(), failCell: -1 };
    for (let cycle = 0; cycle < 600; cycle++) {
      if (st.work > sliceEnd) return { status: st.work > cap ? 'cap' : 'stall', unknowns: countU() };
      const order = [];
      for (let i = 0; i < g.length; i++) if (g[i] === U) order.push(i);
      if (!order.length) return { status: 'solved', unknowns: 0 };
      order.sort((a, b) => (Math.abs(belief[b] - 0.5) - Math.abs(belief[a] - 0.5)) || (a - b));
      if (cfg.shuffle) {
        // Banded shuffle of the fix order: coarse confidence priority is
        // kept, but near-tied cells are decided in a seeded varying order,
        // so each repair is a genuinely different trajectory sample rather
        // than a replay of the same deterministic cascade.
        const band = 48;
        for (let lo = 0; lo < order.length; lo += band) {
          const hi = Math.min(order.length, lo + band);
          for (let q = hi - 1; q > lo; q--) {
            const r = lo + Math.floor(rng() * (q - lo + 1));
            const tmp = order[q]; order[q] = order[r]; order[r] = tmp;
          }
        }
      }
      let fixedThisBatch = 0;
      let flippedInBatch = false;
      for (const cell of order) {
        if (g[cell] !== U) continue;
        if (fixedThisBatch >= cfg.batch) break;
        const conf = Math.abs(belief[cell] - 0.5);
        const v = belief[cell] >= 0.5 ? F : E;
        const mark = trail.length;
        const s = assignAndPropagate(cell, v);
        if (s === 'solved') { fixLog.push({ cell, val: v, conf, mark, flipped: false }); return { status: 'solved', unknowns: 0 }; }
        if (s === 'cap') return { status: 'cap', unknowns: countU() };
        if (s === 'contradiction') {
          undo(mark);
          const alt = v === F ? E : F;
          const s2 = assignAndPropagate(cell, alt);
          if (s2 === 'solved') { fixLog.push({ cell, val: alt, conf, mark, flipped: true }); return { status: 'solved', unknowns: 0 }; }
          if (s2 === 'cap') return { status: 'cap', unknowns: countU() };
          if (s2 === 'contradiction') {
            undo(mark);
            return { status: 'poisoned', unknowns: countU(), failCell: cell };
          }
          fixLog.push({ cell, val: alt, conf, mark, flipped: true });
          fixedThisBatch++;
          flippedInBatch = true;
          break; // beliefs are stale after a flip: refresh before continuing
        }
        fixLog.push({ cell, val: v, conf, mark, flipped: false });
        fixedThisBatch++;
      }
      if (!countU()) return { status: 'solved', unknowns: 0 };
      if (!fixedThisBatch && !flippedInBatch) return { status: 'stall', unknowns: countU() };
      bs = runBP2(cfg.refreshIters, 0.025, lambda);
      if (bs === 'cap') return { status: 'cap', unknowns: countU() };
      if (bs === 'contradiction') return { status: 'poisoned', unknowns: countU(), failCell: -1 };
    }
    return { status: 'stall', unknowns: countU() };
  }

  // Bounded belief-ordered DFS on the current residual (insurance for when
  // LNS walks the residual down to a tractable size). Decisions are made
  // directly on the trail and unwound on failure; fixLog is untouched.
  function dfsFinish(budget) {
    const endWork = Math.min(cap, st.work + budget);
    const baseMark = trail.length;
    const order = [];
    for (let i = 0; i < g.length; i++) if (g[i] === U) order.push(i);
    order.sort((a, b) => (Math.abs(belief[b] - 0.5) - Math.abs(belief[a] - 0.5)) || (a - b));
    const stack = [];
    let nodes = 0, scanFrom = 0;
    for (;;) {
      if (++nodes > 200000 || st.work > endWork) { undo(baseMark); return st.work > cap ? 'cap' : 'fail'; }
      let cell = -1, cellPos = -1;
      for (let q = scanFrom; q < order.length; q++) if (g[order[q]] === U) { cell = order[q]; cellPos = q; break; }
      if (cell === -1 && scanFrom > 0) for (let q = 0; q < scanFrom; q++) if (g[order[q]] === U) { cell = order[q]; cellPos = q; break; }
      if (cell === -1) return 'solved';
      scanFrom = cellPos + 1;
      const v = belief[cell] >= 0.5 ? F : E;
      stack.push({ cell, alt: v === F ? E : F, mark: trail.length, pos: cellPos });
      let s = assignAndPropagate(cell, v);
      while (s === 'contradiction') {
        let flipped = false;
        while (stack.length) {
          const top = stack[stack.length - 1];
          undo(top.mark);
          if (top.alt !== null) {
            const av = top.alt; top.alt = null;
            s = assignAndPropagate(top.cell, av);
            scanFrom = top.pos + 1;
            flipped = true;
            break;
          }
          if (top.pos < scanFrom) scanFrom = top.pos;
          stack.pop();
        }
        if (!flipped) { undo(baseMark); return 'fail'; }
      }
      if (s === 'solved') return 'solved';
      if (s === 'cap') { undo(baseMark); return 'cap'; }
    }
  }

  // Probe pass over the residual (BP3's gate, applied at LNS density where
  // round 5 measured it powerful): for each unknown cell in confidence
  // order, propagate a copy with the ALT value; a contradiction proves the
  // BP value under the current decisions, so commit it for real. Commits
  // join fixLog as ordinary decisions. Returns commit count, 'solved', or
  // 'cap'. A commit that itself contradicts means the state was poisoned
  // deeper than probing can see: stop and let destroy handle it.
  const probeSt = { scratch: sc, wscratch: cs, work: 0, cap: 0, probeShare: 0 };
  function probePass(limit) {
    const cand = [];
    for (let i = 0; i < g.length; i++) if (g[i] === U) cand.push(i);
    cand.sort((a, b) => (Math.abs(belief[b] - 0.5) - Math.abs(belief[a] - 0.5)) || (a - b));
    let commits = 0, probes = 0;
    for (const cell of cand) {
      if (g[cell] !== U) continue;
      if (probes >= limit || st.work > sliceEnd) break;
      const v = belief[cell] >= 0.5 ? F : E;
      const alt = v === F ? E : F;
      const g2 = Int8Array.from(g);
      g2[cell] = alt;
      const dr = new Uint8Array(H), dc = new Uint8Array(W);
      dr[(cell / W) | 0] = 1; dc[cell % W] = 1;
      probeSt.work = st.work; probeSt.cap = Math.min(cap, sliceEnd);
      const ps = propagate(p, g2, probeSt, dr, dc);
      st.work = probeSt.work;
      probes++;
      if (ps === 'solved') { if (verify(p, g2)) { g.set(g2); return 'solved'; } }
      if (st.work > cap) return 'cap';
      if (ps === 'contradiction') {
        const mark = trail.length;
        const s = assignAndPropagate(cell, v);
        if (s === 'cap') return 'cap';
        if (s === 'contradiction') { undo(mark); return commits; }
        fixLog.push({ cell, val: v, conf: Math.abs(belief[cell] - 0.5), mark, flipped: false });
        commits++;
        if (s === 'solved') return 'solved';
      }
    }
    return commits;
  }

  // Dynamic most-constrained-first DFS on the current residual: pick the
  // unknown cell whose row+column hold the fewest other unknowns (counts
  // maintained incrementally from trail diffs). This is the exact finisher
  // for residuals the LNS walk has shrunk; unlike the static-order finishers
  // of rounds 3-5 it re-picks the branch cell at every node.
  function dfsDyn(budget) {
    const endWork = Math.min(cap, st.work + budget);
    const baseMark = trail.length;
    const rowU = new Int32Array(H), colU = new Int32Array(W);
    for (let i = 0; i < g.length; i++) if (g[i] === U) { rowU[(i / W) | 0]++; colU[i % W]++; }
    function assignC(cell, v) {
      const before = trail.length;
      const s = assignAndPropagate(cell, v);
      for (let q = before; q < trail.length; q++) { const c = trail[q]; rowU[(c / W) | 0]--; colU[c % W]--; }
      uNow -= trail.length - before;
      return s;
    }
    function undoC(mark) {
      uNow += trail.length - mark;
      for (let q = mark; q < trail.length; q++) { const c = trail[q]; rowU[(c / W) | 0]++; colU[c % W]++; }
      undo(mark);
    }
    const stack = [];
    let nodes = 0;
    let uNow = 0;
    for (let i = 0; i < g.length; i++) if (g[i] === U) uNow++;
    let minU = uNow;
    for (;;) {
      if (++nodes > 50000000 || st.work > endWork) { undoC(baseMark); if (cfg.log) cfg.log(`dfsDyn: fail nodes=${nodes} minU=${minU}`); return st.work > cap ? 'cap' : 'fail'; }
      let cell = -1, bestScore = Infinity, bestConf = -1;
      for (let i = 0; i < g.length; i++) {
        if (g[i] !== U) continue;
        const s = rowU[(i / W) | 0] + colU[i % W];
        const cf = Math.abs(belief[i] - 0.5);
        if (s < bestScore || (s === bestScore && cf > bestConf)) { bestScore = s; bestConf = cf; cell = i; }
      }
      if (cell === -1) return 'solved';
      if (uNow < minU) minU = uNow;
      const v = belief[cell] >= 0.5 ? F : E;
      if (sink) sink.cells.add(cell);
      stack.push({ cell, alt: v === F ? E : F, mark: trail.length });
      let s = assignC(cell, v);
      while (s === 'contradiction') {
        let flipped = false;
        while (stack.length) {
          const top = stack[stack.length - 1];
          undoC(top.mark);
          if (top.alt !== null) {
            const av = top.alt; top.alt = null;
            s = assignC(top.cell, av);
            flipped = true;
            break;
          }
          stack.pop();
        }
        if (!flipped) { undoC(baseMark); if (cfg.log) cfg.log(`dfsDyn: EXHAUSTED nodes=${nodes} minU=${minU}`); return 'exhausted'; }
      }
      if (s === 'solved') return 'solved';
      if (s === 'cap') { undoC(baseMark); return 'cap'; }
    }
  }

  function snapshot() {
    return { fixLog: fixLog.map((e) => ({ ...e })), unknowns: countU() };
  }

  // Conflict-directed repair with persistent forced flips. dfsDyn is proven
  // sound and near-instant on satisfiable frontiers (planted-frontier test:
  // 400 blanked cells re-solved in ~1.4k work), so an 'exhausted' verdict is
  // a trustworthy proof that the current frontier is wrong. Each proof names
  // its conflict lines; we force the least-certain frontier decision inside
  // them to the OPPOSITE value and keep that deviation permanently, so the
  // refill cannot simply re-commit the same poison (the failure mode of the
  // destroy-only loop). Accumulated flips turn repair into a search over
  // frontier variants, one proof-guided deviation at a time.
  function conflictRepair(maxRounds, dfsBudget) {
    const forced = new Map(); // cell -> forced value (deviation from frontier)
    let deepStrikes = 0;
    for (let round = 0; round < maxRounds; round++) {
      if (st.work > sliceEndHard) return 'cap';
      if (round > 0 || forced.size) {
        const base = fixLog.filter((e) => !forced.has(e.cell));
        const forcedDecs = [...forced.entries()].map(([cell, val]) => ({ cell, val, conf: 0, flipped: true }));
        const rr = replay([...forcedDecs, ...base]);
        if (rr === 'cap') return 'cap';
        if (rr === 'solved' || !countU()) { if (verify(p, g)) return 'solved'; }
      }
      if (countU() > 0 && !cfg.repairCore) {
        const r = decimL(cfg.lambdaSet[round % cfg.lambdaSet.length], cfg.refreshIters + 6);
        if (r.status === 'solved') return verify(p, g) ? 'solved' : 'fail';
        if (r.status === 'cap') return 'cap';
      }
      if (!countU()) return verify(p, g) ? 'solved' : 'fail';
      runBP2(cfg.refreshIters + 6, 0.02, cfg.lambdaSet[0]);
      sink = { rows: new Set(), cols: new Set(), cells: new Set() };
      const s = dfsDyn(dfsBudget);
      const snk = sink; sink = null;
      log(`repair round=${round} dfs=${s} sinkRows=${snk.rows.size} sinkCols=${snk.cols.size} branchCells=${snk.cells.size} forced=${forced.size} unknowns=${countU()} work=${st.work}`);
      if (s === 'solved') return verify(p, g) ? 'solved' : 'fail';
      if (s === 'cap' || st.work > sliceEndHard) return 'cap';
      if (s !== 'exhausted' && ++deepStrikes >= 2) return 'fail';
      // Flip target: least-certain unforced frontier decision inside the
      // conflict lines (fixLog order is confidence order, so also prefer
      // later indices on ties).
      let pick = null;
      for (let i = 0; i < fixLog.length; i++) {
        const e = fixLog[i];
        if (forced.has(e.cell)) continue;
        const cx = e.cell % W, cy = (e.cell / W) | 0;
        if (!snk.rows.has(cy) && !snk.cols.has(cx)) continue;
        if (!pick || e.conf <= pick.e.conf) pick = { e, i };
      }
      if (!pick) return 'fail';
      forced.set(pick.e.cell, pick.e.val === F ? E : F);
      log(`repair round=${round} flip cell=${pick.e.cell} ${pick.e.val}->${pick.e.val === F ? E : F} conf=${pick.e.conf.toFixed(3)}`);
    }
    return 'fail';
  }

  // Choose the fixLog indices to destroy this iteration.
  function pickDestroy(strat, failCell) {
    const idx = new Set();
    const n = fixLog.length;
    if (!n) return idx;
    const maxDestroy = Math.max(8, Math.floor(n * 0.35));
    if (strat === 0) {
      // Spatial block: every decision whose cell lies in a seeded rectangle.
      const bw = Math.max(6, Math.ceil(W * (0.16 + 0.16 * rng())));
      const bh = Math.max(6, Math.ceil(H * (0.16 + 0.16 * rng())));
      const x0 = Math.floor(rng() * (W - bw + 1)), y0 = Math.floor(rng() * (H - bh + 1));
      for (let i = 0; i < n; i++) {
        const cx = fixLog[i].cell % W, cy = (fixLog[i].cell / W) | 0;
        if (cx >= x0 && cx < x0 + bw && cy >= y0 && cy < y0 + bh) idx.add(i);
      }
      if (idx.size < 5) { idx.clear(); strat = 1; }
    }
    if (strat === 1) {
      // Suffix: rewind the last ~8-18% of the trajectory.
      const k = Math.max(10, Math.floor(n * (0.08 + 0.10 * rng())));
      for (let i = Math.max(0, n - k); i < n; i++) idx.add(i);
    } else if (strat === 2) {
      // Fail-zone + low-confidence: decisions sharing the failed cell's row
      // or column, plus the least-confident decisions overall.
      if (failCell >= 0) {
        const fy = (failCell / W) | 0, fx = failCell % W;
        for (let i = 0; i < n; i++) {
          const cx = fixLog[i].cell % W, cy = (fixLog[i].cell / W) | 0;
          if (cx === fx || cy === fy) idx.add(i);
        }
      }
      const byConf = fixLog.map((e, i) => [e.conf, i]).sort((a, b) => a[0] - b[0]);
      const k = Math.max(8, Math.floor(n * 0.08));
      for (let q = 0; q < Math.min(k, byConf.length); q++) idx.add(byConf[q][1]);
    } else if (strat === 3) {
      // Random thinning: each decision destroyed with probability ~0.10.
      for (let i = 0; i < n; i++) if (rng() < 0.10) idx.add(i);
      if (idx.size < 8) for (let i = Math.max(0, n - 12); i < n; i++) idx.add(i);
    } else if (strat === 4) {
      // Residual zone: decisions in the rows/columns carrying the most
      // residual unknowns — the constraints shaping the stuck component,
      // which is where the poison must sit. Each destroyed with p=0.5.
      const rowU = new Float64Array(H), colU = new Float64Array(W);
      for (let i = 0; i < g.length; i++) if (g[i] === U) { rowU[(i / W) | 0]++; colU[i % W]++; }
      const rows = [...rowU.keys()].sort((a, b) => rowU[b] - rowU[a]).slice(0, Math.max(3, H >> 3));
      const cols = [...colU.keys()].sort((a, b) => colU[b] - colU[a]).slice(0, Math.max(3, W >> 3));
      const rSet = new Set(rows), cSet = new Set(cols);
      for (let i = 0; i < n; i++) {
        const cx = fixLog[i].cell % W, cy = (fixLog[i].cell / W) | 0;
        if ((rSet.has(cy) || cSet.has(cx)) && rng() < 0.5) idx.add(i);
      }
      if (idx.size < 8) { idx.clear(); for (let i = Math.max(0, n - 12); i < n; i++) idx.add(i); }
    }
    if (idx.size > maxDestroy) {
      // Trim from the front (keep the earliest decisions — cheapest replay).
      const arr = [...idx].sort((a, b) => a - b);
      idx.clear();
      for (let q = arr.length - maxDestroy; q < arr.length; q++) idx.add(arr[q]);
    }
    return idx;
  }

  // Soundness self-test hook: with cfg.testFrontier set (a partial grid),
  // skip all search machinery and run only dfsDyn on that frontier.
  if (cfg.testFrontier) {
    for (let i = 0; i < g.length; i++) { g[i] = cfg.testFrontier[i]; if (g[i] !== 0) trail.push(i); }
    const s0 = runBP2(cfg.refreshIters + 6, 0.02, cfg.lambdaSet[0]);
    const s = s0 === 'contradiction' ? 'contradiction' : dfsDyn(cfg.testBudget || 200000);
    log(`testDyn: bp=${s0} dfs=${s} work=${st.work}`);
    return s === 'solved' && verify(p, g) ? g : null;
  }
  // Core-frontier test: keep only the initial frontier's decisions with
  // conf <= cfg.coreConf, replay them, and let dfsDyn complete the rest.
  if (cfg.coreOnly) {
    const r0 = decimL(cfg.lambdaSet[0], cfg.bpIters);
    console.error(`[core] decimL status=${r0.status} work=${st.work} frontier=${fixLog.length} unknowns=${countU()}`);
    if (r0.status === 'solved') return verify(p, g) ? g : null;
    const core = fixLog.filter((e) => e.conf >= cfg.coreConf);
    log(`core: frontier=${fixLog.length} core=${core.length} at conf>=${cfg.coreConf}`);
    const wCore = st.work;
    const rr = replay(core.map((e) => ({ ...e })));
    console.error(`[core] replay=${rr} work=${st.work} (delta=${st.work - wCore}) residual=${countU()} coreN=${core.length}`);
    if (rr === 'solved' || !countU()) return verify(p, g) ? g : null;
    if (rr === 'cap') return null;
    runBP2(cfg.refreshIters + 6, 0.02, cfg.lambdaSet[0]);
    console.error(`[core] after BP refresh work=${st.work} residual=${countU()}`);
    const wDfs = st.work;
    const s = dfsDyn(Math.max(0, sliceEndHard - st.work));
    console.error(`[core] dfsDyn=${s} workDelta=${st.work - wDfs} totalWork=${st.work} residual=${countU()}`);
    log(`core: dfs=${s} unknowns=${countU()} work=${st.work}`);
    return s === 'solved' && verify(p, g) ? g : null;
  }
  const energy = (r) => r.unknowns;
  let r = decimL(cfg.lambdaSet[0], cfg.bpIters);
  log(`lns start: status=${r.status} unknowns=${r.unknowns} work=${st.work}`);
  if (r.status === 'solved') return verify(p, g) ? g : null;
  if (r.status === 'cap' || st.work > sliceEnd) return null;
  let best = snapshot();
  let bestE = energy(r);
  if (cfg.repair) {
    if (cfg.repairCore) {
      const core = fixLog.filter((e) => e.conf >= (cfg.coreConf ?? 0.49));
      log(`repairCore: frontier=${fixLog.length} core=${core.length}`);
      const rr = replay(core.map((e) => ({ ...e })));
      if (rr === 'solved' || !countU()) { if (verify(p, g)) return g; }
      if (rr === 'cap') return null;
    }
    const rs = conflictRepair(cfg.repairRounds || 12, cfg.repairDFS || 40000);
    if (rs === 'solved') return g;
    if (rs === 'cap') return null;
    if (countU() < bestE) { best = snapshot(); bestE = countU(); }
  }
  let failCell = r.failCell ?? -1;
  let sinceImprove = 0;
  let plateau = 0;
  for (let iter = 1; iter <= cfg.maxIter; iter++) {
    if (st.work > sliceEnd) break;
    let idx, stratLabel;
    if (plateau >= cfg.plateauLimit) {
      // Core restart: keep only the >=0.999-bucket decisions (measured
      // ~99.7% clean) and re-decide everything else from that dense core.
      idx = new Set();
      for (let i = 0; i < fixLog.length; i++) if (fixLog[i].conf < 0.499) idx.add(i);
      if (!idx.size || idx.size === fixLog.length) { idx.clear(); for (let i = 0; i < fixLog.length; i++) if (rng() < 0.6) idx.add(i); }
      stratLabel = 'core';
      plateau = 0;
    } else {
      const strat = (iter - 1) % 5;
      idx = pickDestroy(strat, failCell);
      stratLabel = String(strat);
    }
    const ds = destroy(idx);
    if (ds === 'cap' || st.work > sliceEnd) break;
    if (ds === 'solved' || !countU()) { if (verify(p, g)) return g; }
    const lambda = cfg.lambdaSet[iter % cfg.lambdaSet.length];
    r = decimL(lambda, cfg.refreshIters + 6);
    log(`lns iter=${iter} strat=${stratLabel} destroyed=${idx.size} status=${r.status} unknowns=${r.unknowns} work=${st.work}`);
    if (r.status === 'solved') return verify(p, g) ? g : null;
    if (r.status === 'cap') break;
    if (r.failCell !== undefined && r.failCell >= 0) failCell = r.failCell;
    const E = energy(r);
    if (E < bestE) {
      best = snapshot(); bestE = E; sinceImprove = 0; plateau = 0;
      // A new-best frontier at a tractable residual gets an exact attempt
      // immediately — its frontier may be satisfiable even though
      // decimation could not complete it.
      const u = countU();
      if (u > 0 && u <= cfg.dfsResidual) {
        const s = dfsDyn(Math.min(cfg.dfsSlice, Math.max(0, sliceEnd - st.work)));
        if (s === 'solved') return verify(p, g) ? g : null;
        if (s === 'cap') break;
      }
    } else {
      sinceImprove++;
      plateau++;
      if (E > bestE && sinceImprove >= 3) {
        const rr = replay(best.fixLog.map((e) => ({ ...e })));
        if (rr === 'solved' || !countU()) { if (verify(p, g)) return g; }
        if (rr === 'cap') break;
        sinceImprove = 0;
      }
    }
  }
  // Walk-core finish: cut the walk's best frontier to its certain core and
  // let the exact DFS complete it (the root-frontier core recipe, applied
  // to the denser walk frontier).
  if (cfg.walkCore && bestE > 0 && st.work <= sliceEndHard) {
    sliceEnd = sliceEndHard;
    const rr = replay(best.fixLog.map((e) => ({ ...e })));
    if (rr !== 'cap' && countU() > 0) {
      const core = fixLog.filter((e) => e.conf >= (cfg.coreConf ?? 0.49));
      log(`walkCore: best=${bestE} frontier=${fixLog.length} core=${core.length}`);
      const rc = replay(core.map((e) => ({ ...e })));
      if (rc === 'solved' || !countU()) { if (verify(p, g)) return g; }
      if (rc !== 'cap') {
        console.error(`[walkCore] coreN=${core.length} residual=${countU()} work=${st.work}`);
        runBP2(cfg.refreshIters + 6, 0.02, cfg.lambdaSet[0]);
        const wDfs = st.work;
        const s = dfsDyn(Math.max(0, sliceEndHard - st.work));
        console.error(`[walkCore] dfsDyn=${s} workDelta=${st.work - wDfs} totalWork=${st.work} residual=${countU()}`);
        log(`walkCore: dfs=${s} unknowns=${countU()} work=${st.work}`);
        if (s === 'solved') return verify(p, g) ? g : null;
      }
    }
  }
  // Post-walk conflict repair on the best state seen.
  if (cfg.repair && bestE > 0 && st.work <= sliceEndHard) {
    sliceEnd = sliceEndHard;
    const rr = replay(best.fixLog.map((e) => ({ ...e })));
    if (rr !== 'cap' && countU() > 0) {
      const rs = conflictRepair(cfg.repairRounds || 12, cfg.repairDFS || 40000);
      if (rs === 'solved') return g;
      if (rs === 'cap') return null;
    }
  }
  // Relaxation ladder: the best frontier may be jointly unsatisfiable
  // (dfsDyn proved exactly that, cheaply, on case001) and ALL its decisions
  // are individually confident — confidence cannot rank the poison. So the
  // rungs drop decisions STRUCTURALLY (seeded random fractions and a
  // spatial block) and let the exact dynamic DFS re-derive the freed region
  // with backtracking. A rung that exhausts proves its kept subset is still
  // poisoned; over rungs the odds grow that some rung frees every poisoned
  // cell while keeping a frontier the DFS can complete.
  if (cfg.ladder && bestE > 0 && st.work <= sliceEndHard) {
    sliceEnd = sliceEndHard;
    const total = cfg.finalDFS || 300000;
    const plans = [
      { kind: 'all', frac: 0 },
      { kind: 'rand', frac: 0.15 },
      { kind: 'rand', frac: 0.30 },
      { kind: 'block', frac: 0.34 },
      { kind: 'rand', frac: 0.45 },
      { kind: 'rand', frac: 0.30 },
    ];
    const per = Math.max(30000, Math.floor(total / plans.length));
    for (let ri = 0; ri < plans.length; ri++) {
      if (st.work > sliceEndHard) break;
      const plan = plans[ri];
      let keep;
      if (plan.kind === 'all') {
        keep = best.fixLog;
      } else if (plan.kind === 'rand') {
        keep = best.fixLog.filter(() => rng() >= plan.frac);
      } else {
        const bw = Math.max(4, Math.round(W * plan.frac)), bh = Math.max(4, Math.round(H * plan.frac));
        const x0 = Math.floor(rng() * Math.max(1, W - bw)), y0 = Math.floor(rng() * Math.max(1, H - bh));
        keep = best.fixLog.filter((e) => {
          const cx = e.cell % W, cy = (e.cell / W) | 0;
          return !(cx >= x0 && cx < x0 + bw && cy >= y0 && cy < y0 + bh);
        });
      }
      if (!keep.length || keep.length === best.fixLog.length && ri > 0) continue;
      const rr = replay(keep.map((e) => ({ ...e })));
      if (rr === 'solved' || !countU()) { if (verify(p, g)) return g; continue; }
      if (rr === 'cap') break;
      runBP2(cfg.refreshIters + 6, 0.02, cfg.lambdaSet[0]);
      const budget = Math.min(per, sliceEndHard - st.work);
      if (budget <= 5000) break;
      const s = dfsDyn(budget);
      log(`lns ladder rung=${ri} kind=${plan.kind} frac=${plan.frac} kept=${keep.length} status=${s} unknowns=${countU()} work=${st.work}`);
      if (s === 'solved') return verify(p, g) ? g : null;
    }
  }
  // Final exact attempt: restore the best state seen and give the dynamic
  // DFS whatever slice remains — the walk may have produced a satisfiable
  // frontier that decimation alone could not complete.
  if (cfg.finalDFS > 0 && bestE > 0 && bestE <= cfg.finalDFSResidual && st.work <= sliceEndHard) {
    sliceEnd = sliceEndHard;
    const rr = replay(best.fixLog.map((e) => ({ ...e })));
    if (rr !== 'cap' && countU() > 0) {
      runBP2(cfg.refreshIters + 6, 0.02, cfg.lambdaSet[0]);
      const s = dfsDyn(Math.min(cfg.finalDFS, sliceEndHard - st.work));
      log(`lns finalDFS: status=${s} unknowns=${countU()} work=${st.work}`);
      if (s === 'solved') return verify(p, g) ? g : null;
    }
  }
  return null;
}

// ---------------- Round 8: multi-frontier tail (candidate K) ----------------
// Rounds 6-7 established: (a) the core-cut lane (decimation frontier -> keep
// conf >= 0.49 -> exact dynamic DFS) is a real finisher when the core is
// clean; (b) a SINGLE frontier's core is often poisoned, and the poison
// lives in the BP fixed point, not the decimation trajectory (salt-only
// diversity changes nothing; lambda diversity does — bigx case031's
// lambda=0.7 core exhausts in 1,270 work while its lambda=0.85 core solves
// outright at 52,916). solveTail therefore generates K frontiers from
// DIFFERENT BP fixed points (lambda / iteration count / shuffle salt),
// core-cuts each, and runs a two-stage exact DFS per core: a soft probe
// budget first; the DFS continues to its hard budget only if the residual
// is actually descending (minU <= descendRatio * U0 at the probe point).
// The probe verdict routes the search:
//   'exhausted' = the core is PROVEN poisoned -> a different fixed point is
//                 the only cure, generate the next frontier;
//   'drown'     = residual not descending -> exact DFS is the wrong tool
//                 for this instance class; stop generating and hand the
//                 remaining budget to the LNS walk (the caller does this);
//   'budget'    = still descending at the hard cap -> try the next
//                 frontier if budget remains (its core may be shallower).
// Every frontier's features (residual size, component count/largest,
// core size, probe verdict, probe minU) are logged via cfg.log so the
// selection signal is measurable from real runs. Deterministic: all
// randomness is puzzle-seeded (mulberry32 with per-frontier salts);
// budgets are work counts only; a grid leaves only via propagate-
// completion + verify(), exactly like the other engines.
function mulberry32r8(a) {
  return function () {
    a |= 0; a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function solveTail(p, st, cfg) {
  const { w: W, h: H } = p;
  st.tailFeats = null;
  st.tailCore = null; // round 11: best probed core, recorded for pass-2 replay
  const cap = st.cap;
  const sc = st.scratch;
  const cs = st.wscratch;
  const sliceEndHard = Math.min(cap, st.work + cfg.slice);
  const sliceEnd = sliceEndHard;
  const log = cfg.log || (() => {});
  const g = new Int8Array(W * H);
  const trail = [];
  function propagateT(dirtyR, dirtyC) {
    let anyR = dirtyR, anyC = dirtyC;
    for (;;) {
      let moved = false;
      if (anyR) {
        for (let y = 0; y < H; y++) {
          if (!anyR[y]) continue;
          anyR[y] = 0;
          for (let x = 0; x < W; x++) sc.line[x] = g[y * W + x];
          if (++st.work > cap) return 'cap';
          if (!deduce(sc.line.subarray(0, W), p.rows[y], sc.out.subarray(0, W), sc)) return 'contradiction';
          for (let x = 0; x < W; x++) { const o = sc.out[x]; if (o !== sc.line[x]) { const i = y * W + x; g[i] = o; trail.push(i); anyC[x] = 1; moved = true; } }
        }
      }
      if (anyC) {
        for (let x = 0; x < W; x++) {
          if (!anyC[x]) continue;
          anyC[x] = 0;
          for (let y = 0; y < H; y++) sc.line[y] = g[y * W + x];
          if (++st.work > cap) return 'cap';
          if (!deduce(sc.line.subarray(0, H), p.cols[x], sc.out.subarray(0, H), sc)) return 'contradiction';
          for (let y = 0; y < H; y++) { const o = sc.out[y]; if (o !== sc.line[y]) { const i = y * W + x; g[i] = o; trail.push(i); anyR[y] = 1; moved = true; } }
        }
      }
      if (!moved) break;
    }
    for (let i = 0; i < g.length; i++) if (g[i] === U) return 'stuck';
    return 'solved';
  }
  function undo(mark) { while (trail.length > mark) g[trail.pop()] = U; }
  function assignAndPropagate(cell, v) {
    g[cell] = v; trail.push(cell);
    const dr = new Uint8Array(H), dc = new Uint8Array(W);
    dr[(cell / W) | 0] = 1; dc[cell % W] = 1;
    return propagateT(dr, dc);
  }

  const mR = new Float64Array(W * H).fill(0.5);
  const mC = new Float64Array(W * H).fill(0.5);
  const belief = new Float64Array(W * H).fill(0.5);
  const prevBelief = new Float64Array(W * H).fill(0.5);
  const wF = new Float64Array(Math.max(W, H)), wE = new Float64Array(Math.max(W, H));
  const lineA = new Int8Array(Math.max(W, H));
  const clamp01 = (v) => Math.min(0.999, Math.max(0.001, v));
  function factorPass(isRow, lambda) {
    const L = isRow ? W : H, N = isRow ? H : W;
    for (let idx = 0; idx < N; idx++) {
      for (let t = 0; t < L; t++) {
        const i = isRow ? idx * W + t : t * W + idx;
        lineA[t] = g[i];
        const incoming = isRow ? mC[i] : mR[i];
        wF[t] = clamp01(incoming); wE[t] = 1 - wF[t];
      }
      st.work += 3;
      if (st.work > cap) return 'cap';
      const tot = countLineW(lineA.subarray(0, L), isRow ? p.rows[idx] : p.cols[idx], wF, wE, cs);
      if (tot === 0) return 'contradiction';
      for (let t = 0; t < L; t++) {
        const i = isRow ? idx * W + t : t * W + idx;
        if (g[i] !== U) continue;
        const margF = cs.fc[t] / tot;
        const incoming = isRow ? mC[i] : mR[i];
        const a = clamp01(margF) / clamp01(incoming);
        const b = clamp01(1 - margF) / clamp01(1 - incoming);
        const raw = a / (a + b);
        const old = isRow ? mR[i] : mC[i];
        const lo = Math.log(raw / (1 - raw)) * lambda + Math.log(old / (1 - old)) * (1 - lambda);
        const msg = 1 / (1 + Math.exp(-lo));
        if (isRow) mR[i] = msg; else mC[i] = msg;
      }
    }
    return 'ok';
  }
  function runBP2(maxIters, deltaStop, lambda, sched) {
    for (let i = 0; i < g.length; i++) {
      if (g[i] !== U) { mR[i] = mC[i] = g[i] === F ? 1 : 0; }
      else if (mR[i] === 0 || mR[i] === 1 || mC[i] === 0 || mC[i] === 1) { mR[i] = 0.5; mC[i] = 0.5; }
    }
    prevBelief.set(belief);
    for (let it = 0; it < maxIters; it++) {
      // Round 11 BP schedule diversity: default (sched undefined/'rows')
      // is the historical sweep order (rows pass, then cols pass).
      // 'cols' reverses the sweep; 'alt' alternates the leading pass
      // per iteration. Schedules converge to different fixed points;
      // decimation cores inherit the difference.
      let s;
      if (sched === 'cols' || (sched === 'alt' && it % 2 === 1)) {
        s = factorPass(false, lambda);
        if (s !== 'ok') return s;
        s = factorPass(true, lambda);
      } else {
        s = factorPass(true, lambda);
        if (s !== 'ok') return s;
        s = factorPass(false, lambda);
      }
      if (s !== 'ok') return s;
      let delta = 0;
      for (let i = 0; i < g.length; i++) {
        if (g[i] !== U) { belief[i] = g[i] === F ? 1 : 0; continue; }
        const a = clamp01(mR[i]) * clamp01(mC[i]);
        const b = clamp01(1 - mR[i]) * clamp01(1 - mC[i]);
        belief[i] = a / (a + b);
        const d = Math.abs(belief[i] - prevBelief[i]);
        if (d > delta) delta = d;
      }
      prevBelief.set(belief);
      if (delta < deltaStop) return 'ok';
    }
    return 'ok';
  }

  // Deterministic per-puzzle seed from the clue text (same recipe as the
  // round-6/7 lanes, so frontier F1 reproduces the packaged J lane).
  let seed = (Math.imul(W, 1000003) ^ Math.imul(H, 999983)) >>> 0;
  for (let y = 0; y < H; y++) for (const c of p.rows[y]) seed = Math.imul(seed ^ (c + 11), 2654435761) >>> 0;
  for (let x = 0; x < W; x++) for (const c of p.cols[x]) seed = Math.imul(seed ^ (c + 77), 2654435761) >>> 0;
  let rng = mulberry32r8(seed);

  const rootStatus = propagateT(new Uint8Array(H).fill(1), new Uint8Array(W).fill(1));
  if (rootStatus === 'solved') return verify(p, g) ? g : null;
  if (rootStatus !== 'stuck') return null;
  const rootMark = trail.length;

  let fixLog = [];
  function countU() { let n = 0; for (let i = 0; i < g.length; i++) if (g[i] === U) n++; return n; }
  function replay(decisions) {
    undo(rootMark);
    fixLog = [];
    for (const e of decisions) {
      if (st.work > sliceEnd) return 'cap';
      if (g[e.cell] !== U) continue;
      const mark = trail.length;
      const s = assignAndPropagate(e.cell, e.val);
      if (s === 'cap') return 'cap';
      if (s === 'contradiction') { undo(mark); continue; }
      fixLog.push({ cell: e.cell, val: e.val, conf: e.conf, mark, flipped: e.flipped });
      if (s === 'solved') return 'solved';
    }
    return 'ok';
  }

  // Verbatim round-6/7 decimation (batch 220, banded shuffle band 48,
  // refresh 8) so frontier F1 is exactly the lane rounds 6-7 measured.
  // Round 11: the frontier object may carry priorAmp (restart BP from a
  // perturbed prior instead of the warm-started messages — a different
  // fixed point, hence a different core) and sched (BP sweep order).
  function decimL(F8) {
    const lambda = F8.lambda, bpIters = F8.bpIters;
    if (F8.priorAmp) {
      for (let i = 0; i < g.length; i++) {
        if (g[i] !== U) continue;
        const v = 0.5 + (rng() - 0.5) * F8.priorAmp;
        mR[i] = v; mC[i] = v;
      }
    }
    let bs = runBP2(bpIters, 0.015, lambda, F8.sched);
    if (bs === 'cap') return { status: 'cap', unknowns: countU() };
    if (bs === 'contradiction') return { status: 'poisoned', unknowns: countU(), failCell: -1 };
    for (let cycle = 0; cycle < 600; cycle++) {
      if (st.work > sliceEnd) return { status: st.work > cap ? 'cap' : 'stall', unknowns: countU() };
      const order = [];
      for (let i = 0; i < g.length; i++) if (g[i] === U) order.push(i);
      if (!order.length) return { status: 'solved', unknowns: 0 };
      order.sort((a, b) => (Math.abs(belief[b] - 0.5) - Math.abs(belief[a] - 0.5)) || (a - b));
      const band = 48;
      for (let lo = 0; lo < order.length; lo += band) {
        const hi = Math.min(order.length, lo + band);
        for (let q = hi - 1; q > lo; q--) {
          const r = lo + Math.floor(rng() * (q - lo + 1));
          const tmp = order[q]; order[q] = order[r]; order[r] = tmp;
        }
      }
      let fixedThisBatch = 0;
      let flippedInBatch = false;
      for (const cell of order) {
        if (g[cell] !== U) continue;
        if (fixedThisBatch >= 220) break;
        const conf = Math.abs(belief[cell] - 0.5);
        const v = belief[cell] >= 0.5 ? F : E;
        const mark = trail.length;
        const s = assignAndPropagate(cell, v);
        if (s === 'solved') { fixLog.push({ cell, val: v, conf, mark, flipped: false }); return { status: 'solved', unknowns: 0 }; }
        if (s === 'cap') return { status: 'cap', unknowns: countU() };
        if (s === 'contradiction') {
          undo(mark);
          const alt = v === F ? E : F;
          const s2 = assignAndPropagate(cell, alt);
          if (s2 === 'solved') { fixLog.push({ cell, val: alt, conf, mark, flipped: true }); return { status: 'solved', unknowns: 0 }; }
          if (s2 === 'cap') return { status: 'cap', unknowns: countU() };
          if (s2 === 'contradiction') {
            undo(mark);
            return { status: 'poisoned', unknowns: countU(), failCell: cell };
          }
          fixLog.push({ cell, val: alt, conf, mark, flipped: true });
          fixedThisBatch++;
          flippedInBatch = true;
          break;
        }
        fixLog.push({ cell, val: v, conf, mark, flipped: false });
        fixedThisBatch++;
      }
      if (!countU()) return { status: 'solved', unknowns: 0 };
      if (!fixedThisBatch && !flippedInBatch) return { status: 'stall', unknowns: countU() };
      bs = runBP2(8, 0.025, lambda, F8.sched);
      if (bs === 'cap') return { status: 'cap', unknowns: countU() };
      if (bs === 'contradiction') return { status: 'poisoned', unknowns: countU(), failCell: -1 };
    }
    return { status: 'stall', unknowns: countU() };
  }

  // Two-stage dynamic DFS (round-6 dfsDyn + a descent gate at the soft
  // budget). Returns {status, minU, nodes, u0}: 'solved' | 'exhausted'
  // (proof the core is poisoned) | 'drown' (soft budget spent, residual
  // not descending) | 'budget' (hard budget spent while still descending)
  // | 'cap'.
  function dfsDyn8(softWork, hardWork) {
    const endSoft = Math.min(cap, sliceEndHard, st.work + softWork);
    const endHard = Math.min(cap, sliceEndHard, st.work + hardWork);
    const baseMark = trail.length;
    const rowU = new Int32Array(H), colU = new Int32Array(W);
    for (let i = 0; i < g.length; i++) if (g[i] === U) { rowU[(i / W) | 0]++; colU[i % W]++; }
    let uNow = 0;
    for (let i = 0; i < g.length; i++) if (g[i] === U) uNow++;
    const u0 = uNow;
    let minU = uNow;
    function assignC(cell, v) {
      const before = trail.length;
      const s = assignAndPropagate(cell, v);
      for (let q = before; q < trail.length; q++) { const c = trail[q]; rowU[(c / W) | 0]--; colU[c % W]--; }
      uNow -= trail.length - before;
      return s;
    }
    function undoC(mark) {
      uNow += trail.length - mark;
      for (let q = mark; q < trail.length; q++) { const c = trail[q]; rowU[(c / W) | 0]++; colU[c % W]++; }
      undo(mark);
    }
    const stack = [];
    let nodes = 0;
    let extended = false;
    for (;;) {
      if (++nodes > 50000000) { undoC(baseMark); return { status: 'budget', minU, nodes, u0 }; }
      if (st.work > endSoft && !extended) {
        // Descent gate (round-8 measurement): at the 12k probe point the
        // cores that go on to solve reach minU <= 70 (case002: 70/870,
        // case015: 65/266, case003: solved inside the probe), while every
        // drowning/poisoned core stalls at minU >= 185. The ratio does
        // NOT separate them (case001 stalls at 0.28, case030 at 0.70);
        // the absolute floor does, on all 8 measured cases.
        if (minU <= cfg.extendMinU) extended = true;
        else { undoC(baseMark); return { status: 'drown', minU, nodes, u0 }; }
      }
      if (st.work > (extended ? endHard : endSoft)) { undoC(baseMark); return { status: st.work > cap ? 'cap' : 'budget', minU, nodes, u0 }; }
      let cell = -1, bestScore = Infinity, bestConf = -1;
      for (let i = 0; i < g.length; i++) {
        if (g[i] !== U) continue;
        const s = rowU[(i / W) | 0] + colU[i % W];
        const cf = Math.abs(belief[i] - 0.5);
        if (s < bestScore || (s === bestScore && cf > bestConf)) { bestScore = s; bestConf = cf; cell = i; }
      }
      if (cell === -1) return { status: 'solved', minU: 0, nodes, u0 };
      if (uNow < minU) minU = uNow;
      const v = belief[cell] >= 0.5 ? F : E;
      stack.push({ cell, alt: v === F ? E : F, mark: trail.length });
      let s = assignC(cell, v);
      while (s === 'contradiction') {
        let flipped = false;
        while (stack.length) {
          const top = stack[stack.length - 1];
          undoC(top.mark);
          if (top.alt !== null) {
            const av = top.alt; top.alt = null;
            s = assignC(top.cell, av);
            flipped = true;
            break;
          }
          stack.pop();
        }
        if (!flipped) { undoC(baseMark); return { status: 'exhausted', minU, nodes, u0 }; }
      }
      if (s === 'solved') return { status: 'solved', minU: 0, nodes, u0 };
      if (s === 'cap') { undoC(baseMark); return { status: 'cap', minU, nodes, u0 }; }
    }
  }

  // Connected components of the residual: two unknowns are coupled when
  // they share a row or a column (a line clue constrains all its cells).
  function components() {
    const parent = new Int32Array(W * H);
    for (let i = 0; i < parent.length; i++) parent[i] = i;
    const find = (a) => { while (parent[a] !== a) { parent[a] = parent[parent[a]]; a = parent[a]; } return a; };
    const uni = (a, b) => { const ra = find(a), rb = find(b); if (ra !== rb) parent[ra] = rb; };
    for (let y = 0; y < H; y++) {
      let first = -1;
      for (let x = 0; x < W; x++) { const i = y * W + x; if (g[i] === U) { if (first < 0) first = i; else uni(first, i); } }
    }
    for (let x = 0; x < W; x++) {
      let first = -1;
      for (let y = 0; y < H; y++) { const i = y * W + x; if (g[i] === U) { if (first < 0) first = i; else uni(first, i); } }
    }
    const sizes = new Map();
    let n = 0;
    for (let i = 0; i < g.length; i++) if (g[i] === U) { const r = find(i); const s = (sizes.get(r) || 0) + 1; sizes.set(r, s); if (s === 1) n++; }
    let max = 0;
    for (const s of sizes.values()) if (s > max) max = s;
    return { n, max };
  }

  // Round 11 replay mode (pass 2 only): instead of regenerating
  // frontiers — which deterministically reproduces the SAME cores and
  // burns the budget the DFS needs — replay the pass-1 best probed core
  // and give one exact DFS the whole slice.
  if (cfg.replayCore) {
    const rc = cfg.replayCore;
    const rr = replay(rc.core);
    if (rr === 'solved' || !countU()) { if (verify(p, g)) return g; }
    if (rr !== 'cap') {
      runBP2(14, 0.02, rc.lambda);
      const B = sliceEndHard - st.work;
      if (B >= 30000) {
        const U0r = countU();
        const dfs = dfsDyn8(B, B);
        log(`tail replay: coreN=${rc.core.length} lambda=${rc.lambda} budget=${B} dfs=${dfs.status} minU=${dfs.minU} work=${st.work}`);
        st.tailFeats = [{ k: rc.k ?? -1, lambda: rc.lambda, genWork: 0, coreN: rc.core.length, U: U0r, nComp: 0, maxComp: 0, dfsStatus: dfs.status, dfsMinU: dfs.minU, dfsWork: B }];
        if (dfs.status === 'solved') { if (verify(p, g)) return g; }
      }
    }
    return null;
  }

  const feats = [];
  const probed = []; // non-exhausted cores, candidates for the Phase-B DFS
  for (let k = 0; k < cfg.frontiers.length; k++) {
    const F8 = cfg.frontiers[k];
    if (k > 0 && sliceEndHard - st.work < cfg.minFrontierBudget) { log(`tail: stop gen, remaining=${sliceEndHard - st.work}`); break; }
    undo(rootMark);
    fixLog = [];
    rng = mulberry32r8((seed ^ (F8.salt || 0)) >>> 0);
    const wGen = st.work;
    const r = decimL(F8);
    if (r.status === 'solved') { log(`tail F${k} lambda=${F8.lambda} iters=${F8.bpIters} salt=${F8.salt || 0} decim=solved work=${st.work}`); if (verify(p, g)) return g; }
    if (r.status === 'cap' || st.work >= sliceEndHard) { log(`tail F${k}: decim cap work=${st.work}`); break; }
    const core = fixLog.filter((e) => e.conf >= cfg.coreConf).map((e) => ({ cell: e.cell, val: e.val, conf: e.conf, flipped: e.flipped }));
    if (!core.length) { log(`tail F${k}: empty core`); continue; }
    const rr = replay(core);
    if (rr === 'solved' || !countU()) { log(`tail F${k} lambda=${F8.lambda}: core replay solved work=${st.work}`); if (verify(p, g)) return g; continue; }
    if (rr === 'cap') break;
    runBP2(14, 0.02, F8.lambda, F8.sched);
    const U0 = countU();
    const comp = components();
    const wDfs = st.work;
    const dfs = dfsDyn8(cfg.probeWork, Math.min(cfg.dfsHard, sliceEndHard - st.work));
    const feat = { k, lambda: F8.lambda, genWork: wDfs - wGen, coreN: core.length, U: U0, nComp: comp.n, maxComp: comp.max, dfsStatus: dfs.status, dfsMinU: dfs.minU, dfsWork: st.work - wDfs };
    feats.push(feat);
    log(`tail F${k} lambda=${F8.lambda} iters=${F8.bpIters} salt=${F8.salt || 0} decim=${r.status} coreN=${core.length} residual=${U0} comps=${comp.n} maxComp=${comp.max} dfs=${dfs.status} minU=${dfs.minU} dfsWork=${st.work - wDfs} work=${st.work}`);
    if (dfs.status === 'solved') { if (verify(p, g)) return g; }
    if (dfs.status === 'cap') break;
    if (dfs.status !== 'exhausted') probed.push({ core, lambda: F8.lambda, minU: dfs.minU, U: U0, k });
    if (dfs.status === 'drown' && probed.every((pr) => pr.minU >= cfg.walkHandoffMinU)) {
      // Every core so far stalls at a high DFS floor (measured: walk-class
      // profiles start at minU 267; the continue-to-next-frontier profile
      // case030 sits at 185, the extend-and-solve profiles at <= 70).
      // Stop feeding the core lane; the caller gives the residue to the
      // LNS walk, the only mechanism that has ever converted this class.
      log(`tail: all cores stall >= ${cfg.walkHandoffMinU} -> walk handoff, remaining=${sliceEndHard - st.work}`);
      break;
    }
    // 'exhausted' = proven poison at this fixed point -> the next fixed
    // point is the only cure. 'drown'/'budget' = this core's DFS stalls
    // or is merely deep -> record it for Phase B and still try the next
    // fixed point while generation budget remains.
  }
  // Round 11: record the best probed core for a possible pass-2 replay
  // (record only; Phase B below re-sorts and uses probed as before).
  if (probed.length) {
    const bp = [...probed].sort((a, b) => a.minU - b.minU)[0];
    st.tailCore = { core: bp.core, lambda: bp.lambda, minU: bp.minU, U: bp.U, k: bp.k };
  }
  // Phase B: one full DFS on the best probed core (lowest probe minU),
  // unless every probed core stalled high (minU >= cfg.phaseBMinU) — that
  // profile is the walk's territory (case016: minU 295 and only the walk
  // has ever converted it), so the remaining budget is handed back.
  if (probed.length && sliceEndHard - st.work >= 30000) {
    probed.sort((a, b) => a.minU - b.minU);
    const best = probed[0];
    if (best.minU < cfg.phaseBMinU) {
      undo(rootMark);
      fixLog = [];
      const rr = replay(best.core);
      if (rr === 'solved' || !countU()) { if (verify(p, g)) return g; }
      if (rr !== 'cap') {
        runBP2(14, 0.02, best.lambda);
        const B = sliceEndHard - st.work;
        const dfs = dfsDyn8(B, B);
        log(`tail phaseB: core F${best.k} probeMinU=${best.minU} budget=${B} dfs=${dfs.status} minU=${dfs.minU} work=${st.work}`);
        if (dfs.status === 'solved') { if (verify(p, g)) return g; }
      }
    } else {
      log(`tail: all cores stall high (best minU=${best.minU}) -> walk handoff, remaining=${sliceEndHard - st.work}`);
    }
  }
  st.tailFeats = feats;
  log(`tail: done feats=${JSON.stringify(feats)} work=${st.work}`);
  return null;
}

const TAIL8 = {
  slice: 240000,
  frontiers: [
    { lambda: 0.7, bpIters: 130, salt: 0 },
    { lambda: 0.85, bpIters: 100, salt: 7919 },
    { lambda: 0.75, bpIters: 115, salt: 31 },
  ],
  coreConf: 0.49,
  probeWork: 12000,
  dfsHard: 90000,
  extendMinU: 110,
  phaseBMinU: 250,
  walkHandoffMinU: 220,
  minFrontierBudget: 45000,
};

// Round 9 (candidate L): mid-tier G ceiling + core-tail config. The
// ceiling is cumulative st.work during the mid solveBP call: the only
// G-dependent mid solve measured (corpus case025) lands at 114,940, so
// 130,000 keeps it with margin while guaranteeing the tail the window
// bpCap(175k) - 130k = 45k. The tail frontier is the measured clean
// fixed point for the resistant mid class (lambda 0.6, 90 iters —
// iters is load-bearing: 110/130 drown where 90 and 160 solve).
const G_MID_CEIL = 130000;
const TAIL_MID = {
  slice: 45000,
  frontiers: [
    { lambda: 0.6, bpIters: 90, salt: 0 },
  ],
  coreConf: 0.49,
  probeWork: 12000,
  dfsHard: 45000,
  extendMinU: 110,
  phaseBMinU: 250,
  walkHandoffMinU: 220,
  minFrontierBudget: 20000,
};

const BP8_CAPS = { phase1Cap: 200000, attBudgetCap: 45000, phase2Cap: 130000 };
// Cumulative ceiling (absolute st.work) for the big-tier G' call: every
// G-dependent solve in the round-8 census lands <= 292,761 cumulative
// (big case039) once attempt budgets are capped; 310,000 keeps them all
// with margin and guarantees the tail >= 170k of the 480k tier cap.
const G8_CUM_CEIL = 310000;


// ---------------- Round 10: set-level second chance (Lane A) ----------------
// The base pipeline's per-instance tier caps strand budget on failure
// paths: on every measured big-tier failure the tail hands off to the
// walk with only ~86-111k left under the tier cap (below the walk's
// 150k gate), while ~200-310k of the set pool sits unspent. The second
// pass redistributes that genuinely unspent pool to the FAILED
// instances only, after every instance has its base output. Solved
// instances are never re-run, so their outputs are byte-identical to
// the base engine. The pass draws cap2 = min(poolLeft, SECOND_CAP) per
// failure and decrements poolLeft by actual spend, so the set's total
// work stays <= CFG.pool (680k) — the analytic worst case (and with it
// the stress profile) is unchanged. Routing uses the base tail's own
// probe record (st.tailFeats), measured in round 10:
//  - DFS-class (a probed core that was never proven poisoned and whose
//    probe floor is <= 250 — the profile whose Phase-B DFS was starved
//    by the tail slice, e.g. big case026's F1: minU 181, residual 588,
//    Phase B skipped for 11k of slice): re-run the tail with only the
//    non-exhausted frontiers and a Phase-B-protecting frontier budget.
//  - Walk-class (every core stalls >= 250 — the profile only the plain
//    LNS walk has ever converted, e.g. bigx case016 at 222k isolated):
//    the plain walk (front.mjs mode=walk recipe: walkCore OFF,
//    probePerIter 260, maxIter 80, dfsSlice 120k — the in-pipeline
//    walkCore variant dies at 50k on this class at every slice), then
//    a late tail (lambda 0.65/140 frontier first — the one descending
//    frontier the base tail never generates) with any remainder.
// Every grid still leaves only via the engines' verify() gates.
const SECOND_CAP = 400000;
const WALK10 = {
  bpIters: 130, lambdaSet: [0.7, 0.85, 0.6], batch: 220, refreshIters: 8,
  maxIter: 80, dfsResidual: 320, dfsSlice: 120000, probePerIter: 260,
  plateauLimit: 7, shuffle: true, seedSalt: 0, finalDFS: 60000,
  finalDFSResidual: 700, ladder: false, repair: false, walkCore: false,
  coreConf: 0.49,
};
function solveSecond(p, st, feats, tailCore) {
  const tier = tierOf(p.w * p.h);
  const big = tier.probeShare === 0;
  const cap2 = st.cap;
  const runWalk = (bpIters) => {
    const rem = cap2 - st.work;
    if (rem < 30000) return null;
    return solveLNS(p, st, { ...WALK10, slice: rem, bpIters, log: st.log8 || (() => {}) });
  };
  // Round 10's late tail (walk-class finisher), shared by round 11 paths.
  const lateTail = (extra) => {
    if (cap2 - st.work < 55000) return null;
    return solveTail(p, st, {
      slice: cap2 - st.work,
      frontiers: [{ lambda: 0.65, bpIters: 140, salt: 104729 }, ...TAIL8.frontiers, ...extra],
      coreConf: 0.49, probeWork: 12000, dfsHard: 150000, extendMinU: 110,
      phaseBMinU: 110, walkHandoffMinU: 220, minFrontierBudget: 45000,
      log: st.log8 || (() => {}),
    });
  };
  if (big) {
    const f1 = Array.isArray(feats) ? feats : [];
    const bestMinU = f1.length ? Math.min(...f1.map((f) => f.dfsMinU)) : Infinity;
    const maxU = f1.length ? Math.max(...f1.map((f) => f.U)) : 0;
    const dfsClass = f1.some((f) => f.dfsStatus !== 'exhausted' && f.dfsMinU <= 250);
    if (dfsClass && tailCore) {
      // Round 11 cluster C1 (descending cores, budget-starved — 11 of
      // 21 fresh-big failures): replay the pass-1 best core and give
      // the exact DFS the whole cap2, instead of round 10's tail
      // re-run, which deterministically regenerated the same cores and
      // burned ~half the budget before Phase B. Walk and late tail
      // remain as fallbacks on any remainder.
      const tg = solveTail(p, st, {
        slice: cap2, frontiers: [], replayCore: tailCore,
        coreConf: 0.49, probeWork: 12000, dfsHard: cap2, extendMinU: 110,
        phaseBMinU: 250, walkHandoffMinU: 220, minFrontierBudget: 0,
        log: st.log8 || (() => {}),
      });
      if (tg) return tg;
      const wg = runWalk(130);
      if (wg) return wg;
      return lateTail([]);
    }
    if (dfsClass) {
      // Round 10 DFS-class path (fallback if no core was recorded).
      const live = f1.filter((f) => f.dfsStatus !== 'exhausted').map((f) => TAIL8.frontiers[f.k]).filter(Boolean);
      const tg = solveTail(p, st, {
        slice: Math.min(cap2, 280000), frontiers: live.length ? live : TAIL8.frontiers,
        coreConf: 0.49, probeWork: 12000, dfsHard: 200000, extendMinU: 110,
        phaseBMinU: 250, walkHandoffMinU: 220, minFrontierBudget: 100000,
        log: st.log8 || (() => {}),
      });
      if (tg) return tg;
      return runWalk(130);
    }
    if (maxU >= 1000) {
      // Round 11 cluster C2 (giant residual / weak BP — 8 of 21): the
      // pass-1 BP fixed points barely commit (residual >= 1000) or are
      // proven poisoned. Run schedule-diverse frontiers FIRST — each a
      // different fixed point, hence a different core. Iteration 3
      // frontier set, from the iteration-1/2 mining evidence: BOTH
      // perturbed-prior recipes that each converted a case the other
      // missed (amp 0.6/130 iters -> fresh case047; amp 0.35/70 iters
      // -> fresh case009), then the lambda-0.5 frontier (best
      // non-perturbed cores in this class), a cols-first sweep, and
      // lambda 0.9. The frontier gate is low (55k): at 150k the
      // first frontier's cost (~75k on case009) silently blocked
      // every later fixed point. walkHandoffMinU is 2600 so a high
      // drown (case039: 2513) cannot hand off before the remaining
      // fixed points have run; the slice and the gate bound the
      // spend, and the walk (which has a measured conversion in
      // this class, fresh case019) always follows on the remainder.
      const tg = solveTail(p, st, {
        slice: Math.min(cap2, 320000),
        frontiers: [
          { lambda: 0.7, bpIters: 130, salt: 977, priorAmp: 0.6 },
          { lambda: 0.7, bpIters: 70, salt: 977, priorAmp: 0.35 },
          { lambda: 0.5, bpIters: 130, salt: 424243 },
          { lambda: 0.85, bpIters: 100, salt: 31337, sched: 'cols' },
          { lambda: 0.9, bpIters: 100, salt: 5150 },
        ],
        coreConf: 0.49, probeWork: 12000, dfsHard: 60000, extendMinU: 110,
        phaseBMinU: 250, walkHandoffMinU: 2600, minFrontierBudget: 55000,
        log: st.log8 || (() => {}),
      });
      if (tg) return tg;
      const wg = runWalk(130);
      if (wg) return wg;
      return lateTail([]);
    }
    if (cap2 - st.work >= 30000) {
      const wg = solveLNS(p, st, { ...WALK10, slice: cap2 - st.work, log: st.log8 || (() => {}) });
      if (wg) return wg;
    }
    // Walk-class moderate (cluster C3): round 10's path verbatim (the
    // measured pass-2 walk conversions in this class — band case020 —
    // ride on the exact walk-then-late-tail order and budgets).
    return lateTail([]);
  }
  const tg = solveTail(p, st, {
    slice: Math.min(cap2, 150000),
    frontiers: [{ lambda: 0.6, bpIters: 90, salt: 0 }, { lambda: 0.7, bpIters: 130, salt: 0 }, { lambda: 0.85, bpIters: 100, salt: 7919 }],
    coreConf: 0.49, probeWork: 12000, dfsHard: 90000, extendMinU: 110,
    phaseBMinU: 250, walkHandoffMinU: 220, minFrontierBudget: 30000,
    log: st.log8 || (() => {}),
  });
  if (tg) return tg;
  return runWalk(90);
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
let poolLeft = CFG.pool;
const jobs = [];
for (let n = 0; n < ids.length; n++) {
  const id = ids[n];
  const p = parse(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const maxK = Math.max(0, ...p.rows.map((c) => c.length), ...p.cols.map((c) => c.length));
  const tier = tierOf(p.w * p.h);
  const cap = Math.max(0, Math.min(poolLeft, tier.cap));
  const st = {
    scratch: makeScratch(Math.max(p.w, p.h), maxK),
    wscratch: makeWScratch(Math.max(p.w, p.h), maxK),
    work: 0,
    cap,
    probeShare: tier.probeShare,
  };
  let grid = null;
  try { grid = solve(p, st); } catch { grid = null; }
  poolLeft = Math.max(0, poolLeft - st.work);
  jobs.push({ id, p, st, grid, feats: st.tailFeats || null, tailCore: st.tailCore || null });
}
// Round 10 Lane A: second-chance pass over the failures only (see the
// Lane A block above for the funding invariant and routing).
for (const job of jobs) {
  if (job.grid) continue;
  const cap2 = Math.max(0, Math.min(poolLeft, SECOND_CAP));
  if (cap2 < 30000) break;
  const p = job.p;
  const maxK = Math.max(0, ...p.rows.map((c) => c.length), ...p.cols.map((c) => c.length));
  const st2 = {
    scratch: makeScratch(Math.max(p.w, p.h), maxK),
    wscratch: makeWScratch(Math.max(p.w, p.h), maxK),
    work: 0,
    cap: cap2,
    probeShare: 0,
  };
  let g2 = null;
  try { g2 = solveSecond(p, st2, job.feats, job.tailCore); } catch { g2 = null; }
  poolLeft = Math.max(0, poolLeft - st2.work);
  if (g2) job.grid = g2;
}
for (const job of jobs) {
  const { id, p, st } = job;
  let grid = job.grid;
  if (!grid) {
    // Best effort: propagate only, unknowns written empty (valid format, keeps the gate).
    grid = new Int8Array(p.w * p.h);
    const s2 = { scratch: st.scratch, work: 0, cap: st.cap };
    propagate(p, grid, s2, new Uint8Array(p.h).fill(1), new Uint8Array(p.w).fill(1));
  }
  const lines = [];
  for (let y = 0; y < p.h; y++) {
    let s = '';
    for (let x = 0; x < p.w; x++) s += grid[y * p.w + x] === F ? '#' : '.';
    lines.push(s);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), lines.join('\n') + '\n');
}
