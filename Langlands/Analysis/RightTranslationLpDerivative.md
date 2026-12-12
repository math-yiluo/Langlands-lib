# Derivatives of right translates in `L²` along one-parameter subgroups

Lean module: `Langlands.Analysis.RightTranslationLpDerivative`.

## Setting

`G` is a second-countable topological group with its Borel σ-algebra and `μ` is an s-finite
right-invariant measure on `G`. Right translation `φ ↦ φ(· k)` on `L²(G, μ)` is the
representation `Langlands.Analysis.compactRightRegular μ` (module
`Langlands.Representation.Unitary.CompactIsotypicCompleteness`; despite the name it needs only
a right-invariant measure, not compactness).

Let `γ : ℝ → G` be continuous with `γ 0 = 1`, and let `a, a' : G → ℂ` be square integrable,
with `a'` continuous, such that for every `g ∈ G` the function `t ↦ a(g γ(t))` is
differentiable on `ℝ` with derivative `a'(g γ(s))` at `s`. In the intended application
`γ(t) = exp(tY)` is a one-parameter subgroup and `a`, `a'` are matrix coefficients
`g ↦ ⟪x, π(g) v⟫` and `g ↦ ⟪x, π(g) dπ(Y) v⟫` of a representation `π`.

## Results

* `inner_compactRightRegular_sub_eq_intervalIntegral` — the weak fundamental theorem of
  calculus: for every `φ ∈ L²(G, μ)` and `t ∈ ℝ`,

  `⟪φ, R(γ t) a − a⟫ = ∫₀ᵗ ⟪φ, R(γ s) a'⟫ ds`,

  where `R = compactRightRegular μ` and `a`, `a'` stand for their classes in `L²`.

* `hasDerivAt_compactRightRegular_oneParameter` — if moreover `μ` is locally finite and inner
  regular on sets of finite measure, then `t ↦ R(γ t) a` is differentiable at `t = 0` as an
  `L²(G, μ)`-valued function, with derivative the class of `a'`.

## Proof

For the first statement, the pointwise fundamental theorem of calculus
(`intervalIntegral.integral_eq_sub_of_hasDerivAt`) gives
`a(g γ(t)) − a(g) = ∫₀ᵗ a'(g γ(s)) ds` for every `g`. Pairing with `φ(g)` and integrating over
`G`, the two integrals are exchanged by Fubini's theorem for interval integrals
(`intervalIntegral_integral_swap`). Its integrability hypothesis holds because the integrand
`(s, g) ↦ ⟪φ(g), a'(g γ(s))⟫` is jointly a.e. strongly measurable (continuity of
`(s, g) ↦ a'(g γ(s))`) and, by the inequality `|⟪u, w⟫| ≤ (|u|² + |w|²)/2` and right
invariance of `μ`, each fibre integral is at most `(‖φ‖² + ‖a'‖²)/2`, uniformly in `s`; the
interval of integration has finite Lebesgue measure.

For the second statement, the strong continuity of right translation on `L²`
(`continuous_compactRightRegular_apply`) makes `s ↦ R(γ s) a'` a continuous `L²`-valued map.
Since inner products with all `φ` determine an element of `L²`, the first statement gives
`R(γ t) a = a + ∫₀ᵗ R(γ s) a' ds` as a Bochner integral in `L²` (the inner product with `φ`
commutes with the interval integral, `ContinuousLinearMap.intervalIntegral_comp_comm`). The
fundamental theorem of calculus for continuous integrands
(`intervalIntegral.integral_hasDerivAt_right`) then gives the derivative `R(γ 0) a' = a'` at
`t = 0`.

This is the standard argument showing that matrix coefficients of smooth vectors are smooth
vectors of the right regular representation; compare Borel–Wallach, *Continuous Cohomology,
Discrete Subgroups, and Representations of Reductive Groups*, 2nd ed. (2000), Chapter IV,
§1–§3 (pp. 76–83), where square integrable coefficients are used to embed a representation
into `L²(G)`.
