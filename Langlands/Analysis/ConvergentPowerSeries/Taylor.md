# Taylor series of analytic functions

For a formal multilinear series `P` on `σ → ℂ`, `ofFormalMultilinearSeries P` is the power series
in the variables `σ` whose coefficient of `X^α`, with `|α| = k`, is `taylorCoeff P α`. This is
the sum of `P_k (e_{s 0}, …, e_{s (k-1)})` over the tuples `s` in which each variable `i` occurs
`α i` times.

## Main results

- `apply_diag_eq_sum_taylorCoeff`: `P_k (y, …, y) = ∑_{|α| = k} taylorCoeff P α · y^α`, by
  multilinear expansion in the standard basis.
- `isConvergent_ofFormalMultilinearSeries`: if `P` has positive radius of convergence, the power
  series is convergent.
- `HasFPowerSeriesAt.eval_ofFormalMultilinearSeries_eventuallyEq` and
  `exists_isConvergent_of_analyticAt`: a function `G` analytic at `p` is, near the origin, the
  evaluation `z ↦ G (p + z)` of a convergent power series.

Together with `Analytic`, this identifies convergent power series with germs of analytic
functions of several complex variables.
