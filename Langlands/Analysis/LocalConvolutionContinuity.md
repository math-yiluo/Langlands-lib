# Continuity of convolutions with bounded compactly supported functions

Module `Langlands.Analysis.LocalConvolutionContinuity` concerns a locally compact topological
group `A` with a left Haar measure `μ`, a bounded measurable compactly supported `φ : A → ℂ`, and
a function `u : A → ℂ` that is square integrable on every compact set (`1_K u ∈ L²` for compact
`K`). The continuity results use `μ.InnerRegularCompactLTTop`.

| Declaration | Content |
| --- | --- |
| `memLp_two_of_test` | a bounded measurable compactly supported `φ` is in `L²(μ)` |
| `continuous_leftTranslate_lp` | `x ↦ φ(x⁻¹ ·)` is continuous from `A` into `L²(μ)` (for `μ` inner regular for compact sets on sets of finite measure, `InnerRegularCompactLTTop`) |
| `integral_mul_eq_inner` | `∫ v ψ dμ = ⟨conj v, ψ⟩` for `v ∈ L²` and `ψ ∈ L²(μ)` |
| `continuous_integral_leftTranslate_mul` | `x ↦ ∫ φ(x⁻¹ b) u(b) db` is continuous |
| `norm_integral_mul_le` | `‖∫ φ u‖ ≤ ‖φ‖₂ ‖1_K u‖₂` for a set `K` containing the support of `φ` with `1_K u ∈ L²` |
| `integrable_smul_orbit_of_test` | for a jointly continuous representation `ρ` of a second countable Hausdorff group on a normed space and a measure finite on compacts, `g ↦ φ(g) • ρ(g) u` is Bochner integrable |

## Proofs

`memLp_two_of_test` is Mathlib's `HasCompactSupport.memLp_of_bound`.

`continuous_leftTranslate_lp`: the map `(x, b) ↦ x⁻¹ b` is continuous and each `b ↦ x⁻¹ b`
preserves `μ`; Mathlib's `Continuous.compMeasurePreservingLp` gives continuity of the translated
`L²` classes.

`integral_mul_eq_inner` unfolds the `L²` inner product (`L2.inner_def`), with
`⟨a, b⟩ = conj a · b` in `ℂ`.

`continuous_integral_leftTranslate_mul`: near a point `x₀` choose a compact neighbourhood `U`;
for `x ∈ U` the function `b ↦ φ(x⁻¹ b)` vanishes outside the compact set `K' = U · supp φ`, so
`∫ φ(x⁻¹ b) u(b) db = ⟨conj(1_{K'} u), φ(x⁻¹ ·)⟩`, which is continuous in `x` by the previous two
lemmas.

`norm_integral_mul_le`: replace `u` by `1_K u` (they agree where `φ ≠ 0`), write the integral as an
inner product and apply Cauchy–Schwarz (`norm_inner_le_norm`).

`integrable_smul_orbit_of_test`: the orbit map `g ↦ ρ(g) u` is continuous, hence bounded on the
compact support of `φ`, so `φ(g) • ρ(g) u` is a bounded strongly measurable function supported in a
set of finite measure.

## Provenance

Standard facts on convolution of `L²_loc` functions with bounded compactly supported functions
on locally compact groups (e.g. G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed.,
§2.5), derived here from Mathlib.
