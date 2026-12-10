# Holomorphy of uniform limits and of parametric integrals

Module `Langlands.Analysis.SeveralComplex.CartanCube.Holomorphy`, namespace
`Langlands.Analysis.SeveralComplex.CartanCube`.

Three facts about holomorphic maps of several complex variables, used by the Cousin splitting
and the Runge approximation. `E` and `F` are complex normed spaces.

## Results

- `differentiableOn_of_tendstoUniformlyOn`. Let `F` be complete, `U ⊆ E` open, `l` a nontrivial
  filter and `f : ι → E → F` with every `f n` complex differentiable on `U`. If `f` tends to `g`
  uniformly on `U` along `l`, then `g` is complex differentiable on `U`.
- `differentiableOn_intervalIntegral_Icc`. Let `E` be finite-dimensional, `W ⊆ E` open, `a ≤ b`
  and `G : E → ℝ → F` with `(z, θ) ↦ G z θ` continuous on `W × [a, b]` and `z ↦ G z θ` complex
  differentiable on `W` for every `θ ∈ [a, b]`. Then `z ↦ ∫ θ in a..b, G z θ` is complex
  differentiable on `W`.
- `differentiable_update`. For a finite coordinate type `σ`, `j : σ` and `ζ : ℂ`, the map `z ↦ Function.update z j ζ` of
  `σ → ℂ` is complex differentiable.

## Proofs

- Uniform limits: around a point `x` of `U` choose a ball of radius `r` in `U`. For `y` in the
  ball of radius `r/2` about `x`, the ball of radius `r/2` about `y` lies in the ball of radius
  `r`. If `M` bounds `f n - f m` on the ball of radius `r`, the Cauchy estimate
  `norm_fderiv_le_of_forall_norm_le` (module
  `Langlands.Analysis.SeveralComplex.ParametricHolomorphy`), applied with radius `r/4` about `y`,
  gives `‖D(f n - f m)(y)‖ ≤ M / (r/4) = 4M/r` on the half-radius ball. Taking `M = εr/8`,
  which uniform convergence provides for `n`, `m` large, the derivatives are uniformly Cauchy on
  the half-radius ball; Mathlib's `hasFDerivAt_of_tendstoUniformlyOn` then gives the derivative
  of `g`.
- Parametric integrals: replace `G z θ` by `G z (Set.projIcc a b hab θ)`, which does not change
  the integral over `[a, b]` and is continuous on `W × ℝ` and holomorphic in `z` for every `θ`,
  and apply `differentiableOn_intervalIntegral_of_continuousOn` from the same module.
- Coordinate insertion: each coordinate of `Function.update z j ζ` is either the constant `ζ` or
  a coordinate projection (`differentiable_pi`).
