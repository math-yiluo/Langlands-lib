# Convergent power series as analytic germs

`toFormalMultilinearSeries F` is the formal multilinear series on `σ → ℂ` whose `k`-th term is
the homogeneous part of degree `k` of `F`. It is written as a sum of products of coordinate
projections indexed by tuples of variables (`tupleMonomial`, `tupleExponent`).

## Main results

- `hasFPowerSeriesOnBall_eval`, `IsConvergent.hasFPowerSeriesAt`, `IsConvergent.analyticAt`:
  the evaluation of a convergent series is analytic at the origin, with power series
  `toFormalMultilinearSeries F`.
- `IsConvergent.eq_zero_of_eval_eventuallyEq_zero`, `IsConvergent.eq_of_eval_eventuallyEq`:
  identity theorem. A convergent series whose evaluation vanishes near the origin is zero. The
  zero function has power series `toFormalMultilinearSeries F` at the origin, so Mathlib's
  `HasFPowerSeriesAt.apply_eq_zero` makes every diagonal value `pₖ(y, …, y)` vanish, for all
  `y`. By `toFormalMultilinearSeries_apply_diag` this diagonal value is the evaluation at `y` of
  the homogeneous part of degree `k` of `F`, a polynomial. A complex polynomial vanishing at every
  point is zero (`MvPolynomial.funext`), so each monomial coefficient of `F` of degree `k` is
  zero.
- `IsConvergent.eval_add_eventuallyEq`, `eval_mul_eventuallyEq`, `eval_sub_eventuallyEq`:
  evaluation is a ring homomorphism on germs at the origin.
