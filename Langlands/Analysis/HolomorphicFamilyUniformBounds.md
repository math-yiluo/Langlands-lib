# Uniform bounds for linear families of holomorphic functions

Module `Langlands.Analysis.HolomorphicFamilyUniformBounds`, namespace
`Langlands.Analysis.HolomorphicFamily`. It imports only Mathlib.

The module proves uniform boundedness principles for families of holomorphic
functions of one complex variable that depend linearly on a parameter in a
complex Banach space. The arguments are standard ones from complex and
functional analysis: Cauchy estimates for Taylor coefficients, combined with
the Banach–Steinhaus theorem (Mathlib's `banach_steinhaus`) or the Baire
category theorem (Mathlib's `nonempty_interior_of_iUnion_of_closed`). The
module follows no particular source; it is analytic infrastructure for
continuing Eisenstein series along a complex line, where the parameter
indexes the sections.

## Conventions

`X` is a complex normed space (`NormedAddCommGroup X`, `NormedSpace ℂ X`). The
uniform boundedness results assume it complete (`CompleteSpace X`). A family is
a function `e : X → ℂ → ℂ`; only its values on a set `Z ⊆ ℂ` matter. Discs are
Mathlib's `Metric.ball`, `Metric.closedBall` and `Metric.sphere`. Taylor
coefficients are taken from Mathlib's Cauchy power series
`cauchyPowerSeries f c R`, the formal multilinear series whose `n`-th term is
`(2πi)⁻¹ ∮_{|z-c|=R} (z-c)^{-n-1} f(z) dz`, packaged as an `n`-multilinear map
on `ℂ`. Its scalar value is the value at `(1, …, 1)`.

## Definitions

- `IsLinearHolomorphicFamilyOn e Z` (a structure in `Prop`): for all `q₁, q₂`,
  `a` and `z ∈ Z`, `e (q₁ + q₂) z = e q₁ z + e q₂ z` and
  `e (a • q) z = a * e q z`, and every `e q` is complex differentiable on `Z`.
  Linearity is required only at points of `Z`.
- `HasLocalUniformBound e z`: there are `ε > 0` and `C` with
  `‖e q w‖ ≤ C * ‖q‖` for every `q` and every `w` in the open disc of radius
  `ε` about `z`.
- `IsLinearHolomorphicFamilyOn.evalCLM`: for `w ∈ Z` and a bound
  `‖e q w‖ ≤ C * ‖q‖` for all `q`, the evaluation `q ↦ e q w` as a continuous
  linear functional on `X` (`evalCLM_apply` gives its values).
- `IsLinearHolomorphicFamilyOn.coeffCLM`: for `R > 0`,
  `closedBall c R ⊆ Z` and a bound `‖e q w‖ ≤ C * ‖q‖` on the circle of
  radius `R` about `c`, the `n`-th Taylor coefficient
  `q ↦ cauchyPowerSeries (e q) c R n (fun _ => 1)` as a continuous linear
  functional on `X`, of norm at most `C * R⁻¹ ^ n` (`coeffCLM_apply` gives its
  values). Additivity and homogeneity follow from the uniqueness of power
  series expansions (`HasFPowerSeriesAt.eq_formalMultilinearSeries`), since
  `e` is linear near `c`.

## Results on Taylor coefficients

- `norm_cauchyPowerSeries_le_of_sphere`: if `‖f z‖ ≤ M` on the circle of radius
  `R > 0` about `c`, then `‖cauchyPowerSeries f c R n‖ ≤ M * R⁻¹ ^ n` (the
  Cauchy estimate, from Mathlib's `norm_cauchyPowerSeries_le`).
- `hasFPowerSeriesOnBall_cauchyPowerSeries`: a function complex
  differentiable on `closedBall c R`, `R > 0`, is the sum of
  `cauchyPowerSeries f c R` on the open disc of radius `R` about `c`.
- `cauchyPowerSeries_eq_of_eventuallyEq`: two functions that agree near `c` and
  are differentiable on closed discs of radii `R, R' > 0` about `c` have the
  same Cauchy power series at `c`, whatever the radii.
- `cauchyPowerSeries_apply_const`: the `n`-th term evaluated at `(y, …, y)` is
  `y ^ n` times its value at `(1, …, 1)`.
- `norm_cauchyPowerSeries_apply_one_le` and `norm_cauchyPowerSeries_eq`: the
  norm of the `n`-th term equals the norm of its value at `(1, …, 1)` (the
  inequality is stated separately).
- `exists_extension_of_coeff_bound`: let `f` be differentiable on
  `closedBall c r`, `r > 0`, and let its Taylor coefficients satisfy
  `‖cauchyPowerSeries f c r n (fun _ => 1)‖ ≤ K * R⁻¹ ^ n` for all `n`, with
  `R > 0`. Then `w ↦ (cauchyPowerSeries f c r).sum (w - c)` is differentiable
  on the disc of radius `R` about `c`, agrees with `f` near `c`, and is
  bounded by `3 * K` on the disc of radius `2/3 · R` about `c`. The radius of
  convergence is at least `R` by `FormalMultilinearSeries.le_radius_of_bound`,
  and the bound sums the geometric series of ratio `2/3`.

## Uniform boundedness

- `IsLinearHolomorphicFamilyOn.hasLocalUniformBound_of_pointwise`
  (`X` complete): if `closedBall z ε ⊆ Z` with `ε > 0`, and every evaluation at
  a point of that closed disc is bounded (`∃ C, ∀ q, ‖e q w‖ ≤ C * ‖q‖`), then
  `HasLocalUniformBound e z`. For each `q`, `e q` is bounded on the compact
  closed disc, and the Banach–Steinhaus theorem applied to the evaluation
  functionals bounds their norms uniformly.
- `IsLinearHolomorphicFamilyOn.hasLocalUniformBound_of_mem_closure`
  (`X` complete, `Z` open): a point `z₁ ∈ Z` adherent to the set of points with
  a local uniform bound has one. Choose `ρ` with the disc of radius `ρ` about
  `z₁` inside `Z`, set `R = ρ/4`, and choose `z₂` with a local uniform bound
  and `|z₁ - z₂| < R/2`. The Taylor coefficients at `z₂`, computed on a small
  circle where the bound holds, are continuous linear functionals `Tₙ`; by
  `cauchyPowerSeries_eq_of_eventuallyEq` they are also the coefficients on the
  circle of radius `R`, so for each `q` the Cauchy estimate bounds `Rⁿ Tₙ q`
  uniformly in `n`. The Banach–Steinhaus theorem gives `C'` with
  `‖Tₙ q‖ ≤ C' ‖q‖ R⁻ⁿ`, and summing the Taylor series gives
  `‖e q w‖ ≤ 2 C' ‖q‖` on the disc of radius `R/2` about `z₂`, a
  neighbourhood of `z₁`.
- `isOpen_setOf_hasLocalUniformBound`: the set of points with a local uniform
  bound is open.
- `IsLinearHolomorphicFamilyOn.hasLocalUniformBound_of_isPreconnected`
  (`X` complete, `Z` open and preconnected): a local uniform bound at one point
  of `Z` gives one at every point of `Z`. The set of points with a bound is
  open and relatively closed in `Z` by the previous results
  (`IsPreconnected.subset_of_closure_inter_subset`).
- `exists_sphere_bound` (`Z` open): a local uniform bound at `c ∈ Z` gives
  `r > 0` with `closedBall c r ⊆ Z` and a bound `‖e q w‖ ≤ C * ‖q‖` on the
  circle of radius `r` about `c`.
- `IsLinearHolomorphicFamilyOn.exists_bounded_extension` (`X` complete):
  suppose `Z` is open, every point of `Z` has a local uniform bound, every
  disc meets `Z` in a preconnected set, `z₀ ∉ Z` is adherent to `Z`, and for
  every `q` there are `ρ > 0` and `G` differentiable on the disc of radius `ρ`
  about `z₀` with `G = e q` on that disc's intersection with `Z`. Then there
  are `ρ > 0` and `Ψ : X → ℂ → ℂ` such that `IsLinearHolomorphicFamilyOn Ψ`
  holds on the disc of radius `ρ` about `z₀`, `‖Ψ q w‖ ≤ C * ‖q‖` there for a
  single `C`, and `Ψ q = e q` on that disc's intersection with `Z`. The radius
  `ρ` and the bound do not depend on `q`, although the hypothesis gives each
  `q` its own radius.

  Proof: choose `cⱼ ∈ Z` with `cⱼ → z₀`, put `δⱼ = |cⱼ - z₀| > 0`, and let
  `Tⱼ,ₙ` be the `n`-th Taylor coefficient at `cⱼ` (`coeffCLM`, on a circle
  from `exists_sphere_bound`). The sets
  `A(j, m) = {q | ∀ n, ‖Tⱼ,ₙ q‖ ≤ m (3δⱼ)⁻ⁿ}` are closed. They cover `X`: given
  `q` with extension `G` on the disc of radius `ρ`, take `j` with `δⱼ < ρ/4`;
  the closed disc of radius `3δⱼ` about `cⱼ` lies in the disc of radius `ρ`,
  the coefficients of `e q` at `cⱼ` are those of `G`, and the Cauchy estimate
  on the circle of radius `3δⱼ` puts `q` in `A(j, ⌈M⌉₊)`. By the Baire category
  theorem some `A(j, m)` contains a ball of radius `η` about some `q₀`;
  subtracting the bounds at `q₀ + x` and `q₀`, and rescaling, gives
  `‖Tⱼ,ₙ q‖ ≤ (4m/η) ‖q‖ (3δⱼ)⁻ⁿ`. Then `Ψ q` is the Taylor series of `e q`
  at `cⱼ` (`exists_extension_of_coeff_bound` with `R = 3δⱼ`), and
  `ρ = δⱼ`: the disc of radius `δⱼ` about `z₀` lies in the disc of radius
  `2δⱼ` about `cⱼ`, where `‖Ψ q w‖ ≤ 3 (4m/η) ‖q‖`. Linearity of `Ψ` and the
  equality `Ψ q = e q` on `Z` follow from the identity theorem
  (`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`) on the disc of
  radius `3δⱼ` and on its preconnected intersection with `Z`, starting from
  agreement near `cⱼ`.

## Connectedness

- `eq_of_mem_segment_of_mem_segment`: for `v ≠ 0`, real `κ ≠ 0` and `s ≠ b`,
  at most one real `t` has `s` on the segment from `b` to `b + v (κ + t i)`.
  Comparing real and imaginary parts of `(s - b)/v = θ (κ + t i)` determines
  first `θ` and then `t`.
- `isPreconnected_convex_diff_finite`: a convex open `U ⊆ ℂ` minus a finite set
  `S` is preconnected. Two points `x ≠ y` of `U \ S` are joined by the broken
  line `x → p t → y` with `p t = x + (y - x)(1/2 + t i)`. For small real `t`
  the point `p t` lies in `U`, which is open and contains the midpoint, so the
  broken line lies in `U` by convexity. By the previous lemma each point of `S`
  lies on the broken lines of at most two values of `t`, and an open interval
  of values of `t` is infinite, so some broken line avoids `S`.

## Differentiating along the diagonal

- `hasDerivAt_clm_apply_of_bounded`: let `L : ℂ → (X →L[ℂ] ℂ)` satisfy
  `‖L z‖ ≤ C` for `z` near `z₀`, let `w ↦ L w x` be differentiable at `z₀` for
  every `x`, and let `q : ℂ → X` have derivative `q'` at `z₀`. Then
  `z ↦ L z (q z)` has derivative
  `deriv (fun w => L w (q z₀)) z₀ + L z₀ q'` at `z₀`. The proof writes
  `L z (q z) - L z₀ (q z₀)` as `(L z - L z₀)(q z₀)` plus
  `L z (q z - q z₀ - (z - z₀) q')` plus `(z - z₀) L z q'`. The middle term is
  `o(z - z₀)` by the uniform bound, and `L z q' - L z₀ q'` tends to `0`.
  No continuity of `L` in the operator norm is assumed.
- `differentiableAt_clm_apply_of_bounded`: the same conclusion as
  differentiability.
