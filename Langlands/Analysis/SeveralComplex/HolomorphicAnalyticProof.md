# Holomorphic functions of several complex variables are analytic: proof

Module `Langlands.Analysis.SeveralComplex.HolomorphicAnalyticProof`, namespace
`Langlands.Analysis.SeveralComplex`. The theorem

* `holomorphicAnalytic : HolomorphicAnalyticStatement`

proves the proposition `HolomorphicAnalyticStatement` of the module
`Langlands.Analysis.SeveralComplex.HolomorphicAnalyticStatement`: for every `d : ℕ`, every
open `U ⊆ Fin d → ℂ` and every `f : (Fin d → ℂ) → ℂ` with `DifferentiableOn ℂ f U`, the
function `f` is analytic at every point of `U` (`AnalyticOnNhd ℂ f U`).

## Proof

The statement is the special case `E = Fin d → ℂ` and `F = ℂ` of the theorem
`analyticOnNhd_of_differentiableOn` of the module
`Langlands.Analysis.SeveralComplex.DifferentiableAnalytic`: a function from a
finite-dimensional complex normed space `E` to a complete complex normed space `F` that is
complex differentiable on an open set `U` is analytic at every point of `U`. Here
`Fin d → ℂ` is finite-dimensional over `ℂ` and `ℂ` is complete. The theorem takes `E` and
`F` in a common universe `Type u`; both `Fin d → ℂ` and `ℂ` lie in `Type 0`, so this
application uses `u = 0`. Its hypotheses `IsOpen U` and `DifferentiableOn ℂ f U` are those of
the statement, so the proof applies it directly.

That theorem is proved by iterated one-variable Cauchy estimates along complex lines
(`‖D^k f(y)‖ ≤ M (e / s)^k k!`), which make the Taylor series of `f` converge to `f` on a
ball; see `Langlands/Analysis/SeveralComplex/DifferentiableAnalytic.md`. The classical proof,
from the Cauchy integral formula on a polydisc, is cited with the statement (J. Lebl,
*Tasty Bits of Several Complex Variables*, version 4.4, Theorem 1.2.1, pp. 20–21).
