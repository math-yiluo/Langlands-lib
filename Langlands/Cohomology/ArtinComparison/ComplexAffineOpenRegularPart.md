# Regular parts in one coordinate of an affine open are holomorphic

Setting as in the module `ComplexAffineOpenCircleIntegral`: `W` is an affine open of a scheme
`X` over `Spec ℂ`, `c : X(ℂ) → ℂ^ι` are coordinates on `W(ℂ)` satisfying `hpoly` (regular
functions on `W` are polynomials in `c`) and, where needed, `hcoord` (each `c j` is regular on
`W`), and `subst x ζ ∈ W(ℂ)` replaces the coordinate `c κ` of `x ∈ W(ℂ)` by `ζ`.

## Results

- `differentiableAt_update_right`: `ζ ↦ update v κ ζ` is holomorphic.
- `differentiableAt_comp_subst` (under `hpoly`): if `x ∈ W(ℂ)` and `f` is holomorphic
  (`IsComplexAnalyticAt`) at `subst x ζ₀`, then `ζ ↦ f (subst x ζ)` is complex differentiable at `ζ₀`. By the normal form
  `exists_analyticOnNhd_ball_coords`, near `ζ₀` this function is
  `ζ ↦ G (update (c x) κ ζ)` with `G` analytic.
- `isComplexAnalyticAt_regPart_coords` (under `hpoly` and `hcoord`): if `x₀ ∈ W(ℂ)` and, for all
  `x` near `x₀`, `f` is holomorphic at every `subst x ζ` with `ζ ≠ 0`, then

  `x ↦ regPart (ζ ↦ f (subst x ζ)) (c x κ)`

  is holomorphic at `x₀`, where `regPart` is the regular part of a function holomorphic on
  `ℂ \ {0}` (module `PuncturedPlaneRegularPart`).

## Proof of the main result

Put `R = ‖c x₀ κ‖ + 1`. By `isComplexAnalyticAt_circleIntegral_coords`, the circle integral
`x ↦ ∮_{|ζ| = R} (ζ - c x κ)⁻¹ f (subst x ζ)` is holomorphic at `x₀`, and so is its product with
`(2πi)⁻¹`. For `x ∈ W(ℂ)` near `x₀` with `‖c x κ‖ < R` (continuity of `c`,
`continuousAt_coords`), the function `ζ ↦ f (subst x ζ)` is holomorphic on `ℂ \ {0}` by
`differentiableAt_comp_subst`, so `regPart_eq_regPartR` identifies its regular part at `c x κ`
with that normalized circle integral.

## Provenance

This combines the Cauchy integral formula for the regular part (Laurent decomposition) with the
holomorphic dependence of integrals on parameters; it is internal to the Library and serves the
module `ProjectiveSpaceTwistRegularPart`.
