# Polynomial growth off a hypersurface forces a polynomial

This module proves a Liouville-type criterion in several complex variables.

## Main statement

`exists_mvPolynomial_eq_of_analyticAt_of_growth`: let `δ` be a nonzero complex polynomial
in the variables `ι` (a finite type) and let `f : (ι → ℂ) → ℂ` be analytic at every point
`c` with `δ(c) ≠ 0`. Suppose `‖f c‖ ≤ C (1 + ‖c‖)^D` at every such point. Then there is a
polynomial `p` with `p(c) = f(c)` at every point `c` with `δ(c) ≠ 0`.

Nothing is assumed about `f` on the hypersurface `δ = 0`. In particular `f` need not be
locally bounded there.

## Auxiliary statements

- `exists_differentiable_extension_of_finset`: a function on `ℂ` that is differentiable
  outside a finite set `S` and bounded there by a continuous function `B` extends to an
  entire function bounded by `B` everywhere. The proof is by induction on `S`. Each point
  is removed with Riemann's removable singularity theorem
  (`Complex.differentiableOn_update_limUnder_of_bddAbove`).
- `eq_sum_range_of_differentiable_of_growth`: an entire function with
  `‖f t‖ ≤ C (1 + ‖t‖)^D` equals its Taylor polynomial of degree `D`. Cauchy's estimate
  on a circle of large radius (`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`)
  shows that the derivatives of order above `D` at `0` vanish. The
  conclusion then follows from `Complex.taylorSeries_eq_of_entire'`.
- `polynomial_eval_aeval_line`: the restriction of a multivariate polynomial to the
  affine line `t ↦ c + t v` is the one-variable polynomial obtained by substituting
  `c i + v i X` for the variables.

## Proof of the main statement

Choose `c₀` with `δ(c₀) ≠ 0`. It exists because a polynomial vanishing at every point
of `ℂ^ι` is zero (`MvPolynomial.funext`). Let `∑ pₙ` be the power series of `f` at `c₀`.
The polynomial sought is `∑_{n ≤ D} pₙ(c - c₀, …, c - c₀)`, written in coordinates by
expanding each multilinear term `pₙ` over the standard basis.

Fix `c` with `δ(c) ≠ 0`, put `v = c - c₀` and `g(t) = f(c₀ + t v)`. The polynomial
`t ↦ δ(c₀ + t v)` is nonzero since it does not vanish at `0`. Hence `g` is
differentiable outside its finitely many roots, and it satisfies a polynomial bound
there. The first auxiliary statement extends `g` to an entire function `G` with a
bound of degree `D`. The second shows that `G` is its Taylor polynomial of degree `D`.
Near `0`, `G` agrees with `g`, and the Taylor coefficients of `g` at `0` are
`pₙ(v, …, v)` (`HasFPowerSeriesAt.compContinuousLinearMap` and
`HasFPowerSeriesOnBall.factorial_smul`). Evaluating at `t = 1` gives
`f(c) = g(1) = ∑_{n ≤ D} pₙ(v, …, v)`.

The removable singularities are used only along complex lines through the fixed good
point `c₀`, so Hartogs-type extension across the hypersurface is not needed.
