# Complex differentiable functions of several variables are analytic

Module `Langlands.Analysis.SeveralComplex.DifferentiableAnalytic`, namespace
`Langlands.Analysis.SeveralComplex`.

`E` is a finite-dimensional complex normed space and `F` a complete complex normed
space, both in the same universe `u` (the Library theorem
`Langlands.Analysis.contDiffOn_of_differentiableOn` used below is stated for one
universe). `D^k f(y)` is Mathlib's `iteratedFDeriv ℂ k f y`, a continuous
`k`-multilinear map with its operator norm.

## Results

- `norm_fderiv_apply_le_of_closedBall` (no finite dimension or completeness needed):
  if `g : E → F` is complex differentiable on an open set `U` containing the closed
  ball `closedBall y ρ` (`ρ > 0`) and `‖g‖ ≤ M` on that ball, then
  `‖Dg(y) v‖ ≤ M ‖v‖ / ρ` for every `v`. This is the one-variable Cauchy estimate
  applied to `t ↦ g (y + t v)` on the disc of radius `ρ / ‖v‖`.
- `norm_iteratedFDeriv_apply_le`: under the same hypotheses on `f` with radius `s`,
  `‖D^k f(y)(v₁, …, v_k)‖ ≤ M (k / s)^k ∏ ‖vᵢ‖` for every `k`.
- `norm_iteratedFDeriv_le`: the operator-norm form `‖D^k f(y)‖ ≤ M (k / s)^k`.
- `pow_self_le_exp_mul_factorial`: `k^k ≤ e^k k!`.
- `norm_iteratedFDeriv_le_factorial`: `‖D^k f(y)‖ ≤ M (e / s)^k k!`.
- `analyticAt_of_differentiableOn`: if `f : E → F` is complex differentiable on an open
  set `U`, then `AnalyticAt ℂ f x` for every `x ∈ U`.
- `analyticOnNhd_of_differentiableOn`: the same as `AnalyticOnNhd ℂ f U`.

This is the classical theorem that holomorphic functions of several complex variables
are analytic, usually derived from the Cauchy integral formula on polydiscs. The proof
here uses only one-variable Cauchy estimates along complex lines.

## Proof

*Iterated estimate*, by induction on `k`, for all centres, radii and bounds at once.
The case `k = 0` is the bound at the centre. For `k + 1`, put `ρ = s / (k + 1)` and
let `g(w) = D^k f(w)(v₂, …, v_{k+1})`. The function `f` is smooth on `U`
(`Langlands.Analysis.contDiffOn_of_differentiableOn`), so `D^k f` and `g` are complex
differentiable on `U`, and `D^{k+1} f(y) v = Dg(y)(v₁)`
(`iteratedFDeriv_succ_apply_left`). For `w` in `closedBall y ρ` the ball of radius
`s − ρ = s k / (k + 1)` about `w` lies in `closedBall y s`, so the induction hypothesis
gives `‖g(w)‖ ≤ M ((k + 1) / s)^k ∏_{i ≥ 2} ‖vᵢ‖` (for `k = 0`, `g = f` and the bound
is the hypothesis itself). The line estimate on the ball of radius `ρ` then yields
`M ((k + 1)/s)^{k+1} ∏ ‖vᵢ‖`.

*Factorial bound.* `k^k / k! ≤ e^k` is the `k`-th term of the exponential series
(`Real.pow_div_factorial_le_exp`).

*Analyticity.* Take `ε > 0` with `ball x ε ⊆ U`, put `r = ε / 4`, and let `M` bound
`‖f‖` on the compact ball `closedBall x (2r)` (`E` is proper). For `y` in `ball x r`
the ball of radius `r` about `y` lies in `closedBall x (2r)`, so
`‖D^k f(y)‖ ≤ M (e / r)^k k!`. Real and complex iterated derivatives of `f` agree
after restriction of scalars and have the same norm
(`ContDiffAt.restrictScalars_iteratedFDeriv`,
`ContinuousMultilinearMap.norm_restrictScalars`), so the underlying real function
satisfies the factorial bounds of
`Langlands.Analysis.hasFPowerSeriesOnBall_realTaylorSeries_of_iteratedFDeriv_le_factorial`
on `ball x r`, and its real Taylor series at `x` converges to `f` on a ball of positive
radius. The complex Taylor series `p n = (n!)⁻¹ • D^n f(x)` has the same values on the
diagonal, `p n (y, …, y) = realTaylorSeries f x n (y, …, y)`, and norms `‖p n‖` no
larger than those of the real series; so its radius is at least that of the real series
(`FormalMultilinearSeries.radius_le_of_le`) and it has the same sums. Hence
`HasFPowerSeriesOnBall f p x r'` for some `r' > 0`.
