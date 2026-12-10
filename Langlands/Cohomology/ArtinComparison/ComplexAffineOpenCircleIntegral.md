# Circle integrals in one coordinate of an affine open are holomorphic

Let `W` be an affine open of a scheme `X` over `Spec ℂ` with coordinates `c : X(ℂ) → ℂ^ι`
satisfying the hypotheses `hpoly` and `hcoord` of the module `ComplexAffineOpenNormalForm`
(regular functions on `W` are polynomials in `c`, and each `c j` is regular on `W`). Suppose the
complex points of `W` carry a substitution `subst x ζ ∈ W(ℂ)` that replaces the coordinate `c κ`
by `ζ` and keeps the others: `c (subst x ζ) = update (c x) κ ζ` for `x ∈ W(ℂ)` (hypotheses `hsW`
and `hsc`; nothing is assumed about `subst` or `c` off `W(ℂ)`).

## Main result

`isComplexAnalyticAt_circleIntegral_coords`: let `x₀ ∈ W(ℂ)` and `R > 0`. If `f` is holomorphic
(`IsComplexAnalyticAt`) at every point `subst x₀ ζ` with `|ζ| = R`, and `‖c x₀ κ‖ ≠ R`, then

`x ↦ ∮_{|ζ| = R} (ζ - c x κ)⁻¹ f (subst x ζ)`

is holomorphic at `x₀`. This is holomorphic dependence of a Cauchy integral on parameters,
over a possibly singular base: no manifold structure on `X(ℂ)` is used.

## Proof

1. For every point `circleMap 0 R s` of the circle, the normal form
   `exists_analyticOnNhd_ball_coords` writes `f = G_s ∘ c` at the points of `W(ℂ)` whose
   coordinates lie in a ball of radius `ε_s` about `c (subst x₀ (circleMap 0 R s))`, with `G_s`
   analytic on that ball.
2. A Lebesgue number for the cover of `[0, 2π]` by the preimages of the half-radius arcs gives a
   subdivision `θ₀ = 0 < θ₁ < ⋯ < θ_{N+1} = 2π` such that each arc `[θ_m, θ_{m+1}]` lies in one of
   these arcs.
3. On a small ball of parameters `v` about `c x₀`, the arc integrands
   `K m v τ = (circleMap 0 R)'(τ) · (circleMap 0 R τ - v κ)⁻¹ · G_{s_m}(update v κ (circleMap 0 R τ))`
   are jointly continuous and holomorphic in `v` (`dist_update_update_lt`,
   `differentiableAt_update_left`). Their interval integrals are holomorphic in `v` by
   `Langlands.Analysis.SeveralComplex.differentiableOn_intervalIntegral_of_continuousOn`, so
   `H v = ∑_m ∫_{θ_m}^{θ_{m+1}} K m v τ dτ` is holomorphic on the ball, hence analytic at
   `c x₀` (`Langlands.Analysis.SeveralComplex.analyticAt_of_differentiableOn`).
4. `x ↦ H (c x)` is holomorphic at `x₀` by `isComplexAnalyticAt_comp_coords`. For `x ∈ W(ℂ)`
   near `x₀` (using `continuousAt_coords`), the circle integral at `x` is the sum of the arc
   integrals (`intervalIntegral.sum_integral_adjacent_intervals`), and on each arc
   `f (subst x ζ) = G_{s_m} (update (c x) κ ζ)` by step 1 and the hypothesis on `subst`. So the
   circle integral agrees with `H ∘ c` near `x₀`.

The two lemmas `dist_update_update_lt` (updating one coordinate of two close vectors by two close
values keeps them close in the sup distance) and `differentiableAt_update_left` (holomorphy of
`v ↦ update v κ ζ`) are auxiliary.

## Provenance

The argument is the standard proof that integrals of holomorphic functions depending
holomorphically on parameters are holomorphic, run on finitely many arcs so that the local
normal forms of `ComplexAffineOpenNormalForm` apply on each.
