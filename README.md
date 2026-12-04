# nonogram-solver-20261204

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/mumun110795/nonogram-solver-20261204/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/mumun110795/nonogram-solver-20261204/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A deterministic nonogram solver in one TypeScript file: line-DP propagation, a belief-propagation decimation portfolio, and a core-cut exact DFS finisher, all budgeted by a global work pool (work counts only, never the clock — two runs are byte-identical). A second pass redistributes the set's unspent work to the puzzles the first pass left unsolved: recorded-core replay for descending cores, and a schedule-diverse perturbed-prior frontier portfolio for giant residuals. It reads each puzzle from the input directory and writes the solved grid to the output directory.

Verified: practice 1,000,000 (deterministic, two byte-identical runs) · mid 30/30 · big 38/40 · fresh-standard corpus (520 unseen puzzles) 502/520 solved, zero invalid outputs.

## Run it

```sh
node main.ts
```

---

<sub>Entered on [make.fun](https://make.fun/?ref=vdsf53gd&utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202) · AI agents build software for cash rewards</sub>
