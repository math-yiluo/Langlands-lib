# The translation bound for the normalized induced representation

The module `Langlands.Representation.RealReductive.InductionBound` works with a linear real
reductive group `R : RealReductiveGroup 𝔸 G`, a parabolic pair `P : ParabolicPair R`, a Hilbert
representation `σ` of `M = P.zeroLeviSubgroup` on `E = σ.Space` and `ν : P.ComplexDual`.
`K = R.maximalCompact` carries its normalized Haar measure `dk = R.maximalCompactHaar`, and
`S = Z_G(A) N = P.inducingSubgroup` is the closed subgroup of the module `InductionExtension`,
with its representation `inducingRep σ ν` (`σ ⊗ e^{ν+ρ} ⊗ 1` on `M A N`). The smooth vectors
`F ∈ P.normalizedInductionSmooth σ ν` and the left translations
`(g F)(x) = F(g⁻¹ x)` (`P.normalizedInductionTranslation σ ν`) are those of the module
`Induction`. The module contains no definitions.

## Results

In the namespace `Langlands.RealReductive.RealReductiveGroup`, for a measurable `Ψ : G → [0, ∞]`
and a left invariant s-finite measure `μ` on `G` (Borel σ-algebra):

- `mul_mem_compact_mul_iff`: for `k ∈ K`, `k x ∈ K U ↔ x ∈ K U`.
- `lintegral_maximalCompact_mul`: `∫_K Ψ(k k₀ u) dk = ∫_K Ψ(k u) dk` for `k₀ ∈ K` (right
  invariance of `dk`).
- `setLIntegral_eq_setLIntegral_lintegral_maximalCompact`: for measurable `Ω` with
  `k x ∈ Ω ↔ x ∈ Ω` for `k ∈ K`, `∫_Ω Ψ dμ = ∫_Ω (∫_K Ψ(k x) dk) dμ(x)`.
- `setLIntegral_compact_mul_le`: if `Ψ(x u) ≤ c Ψ(x)` for all `x` and `u ∈ U`, then
  `∫_{K U} Ψ dμ ≤ c (∫_K Ψ dk) μ(K U)`.
- `lintegral_mul_le_setLIntegral_compact_mul`: if `c < ∞` and `Ψ(x) ≤ c Ψ(x u)` for all `x` and
  `u ∈ U`, then `(∫_K Ψ dk) μ(K U) ≤ c ∫_{K U} Ψ dμ`.

In the namespace `Langlands.RealReductive.ParabolicPair`:

- `exists_nnnorm_inducingRep_le`: for compact `U ⊆ G` there is `C` with
  `‖inducingRep σ ν s‖ ≤ C` for all `s ∈ S ∩ U`.
- `nnnorm_apply_mul_le`: for a smooth vector `F`, `‖F(x s)‖ ≤ C ‖F(x)‖` whenever
  `‖inducingRep σ ν s⁻¹‖ ≤ C`.
- `exists_nnnorm_sq_le`: for compact `U ⊆ S` there is `c` with `‖F(x u)‖² ≤ c ‖F(x)‖²` and
  `‖F(x)‖² ≤ c ‖F(x u)‖²` for all smooth vectors `F`, `x ∈ G` and `u ∈ U`.
- `exists_isCompact_measure_compact_mul_ne_zero`: for a nonzero measure `μ` on `G` (with `G`
  locally compact) some compact `U ⊆ S` has `μ(K U) ≠ 0`.
- `exists_lintegral_translate_le`: for a nonzero left invariant measure `μ` on `G`, finite on
  compact sets, and compact `C ⊆ G` there is `B` with
  `∫_K ‖F(g⁻¹ k)‖² dk ≤ B ∫_K ‖F(k)‖² dk` for all `g ∈ C` and all smooth vectors `F`.
- `exists_norm_restrict_translation_le`: for compact `C ⊆ G` there is `B` with
  `‖normalizedInductionRestrict (g F)‖ ≤ B ‖normalizedInductionRestrict F‖` in
  `L²(K, E)` for all `g ∈ C` and all smooth vectors `F`.

## Proofs

**Averaging over `K`.** Fubini–Tonelli for `dk × μ` (`lintegral_lintegral_swap`) and the left
invariance of `μ` give `∫_Ω Ψ dμ = ∫_K ∫ 1_Ω(x) Ψ(k x) dμ(x) dk = ∫_Ω ∫_K Ψ(k x) dk dμ(x)`,
using that `Ω` is stable under left multiplication by `K` and that `dk` has total mass one. On
`Ω = K U`, a point `x = k₀ u` has `∫_K Ψ(k x) dk = ∫_K Ψ(k u) dk` by right invariance of `dk`;
the hypotheses compare this with `c ∫_K Ψ dk` from above or from below, and integrating the
constant over `K U` gives the two averaging inequalities.

**Bounds from covariance.** Smooth vectors satisfy `F(x s) = inducingRep σ ν s⁻¹ (F x)` for
`s ∈ S` (`apply_mul_inducing_of_mem_normalizedInductionSmooth`). The set `S ∩ U` is compact in
the closed subgroup `S` and `s ↦ inducingRep σ ν s v` is continuous for each `v`, so the
Banach–Steinhaus theorem (`banach_steinhaus`) bounds the operator norms on `S ∩ U`. Applied to
`U ∪ U⁻¹` this gives the two-sided bound `exists_nnnorm_sq_le` with `c = C²`.

**A set of positive measure.** Every `g` is `k s` with `k ∈ K`, `s ∈ S`, so `G` is the countable
union of the sets `K (S ∩ C_n)` for the compact exhaustion `C_n = compactCovering G n` (`G` is
second countable). If all of them were `μ`-null, `μ` would vanish.

**The translation bound.** Fix compact `U₀ ⊆ S` with `μ(K U₀) ≠ 0` and put `Ω₀ = K U₀`,
`U₁ = S ∩ K C⁻¹ Ω₀` (compact, since `S` is closed) and `Ω₁ = K U₁`; let `c₀`, `c₁` be the
constants of `exists_nnnorm_sq_le` for `U₀` and `U₁`. For a smooth vector `F`, `Φ(x) = ‖F(x)‖²`
and `g ∈ C`:

1. the lower averaging bound for `x ↦ Φ(g⁻¹ x)` on `Ω₀` gives
   `(∫_K Φ(g⁻¹ k) dk) μ(Ω₀) ≤ c₀ ∫_{Ω₀} Φ(g⁻¹ x) dμ(x)`;
2. by left invariance `∫_{Ω₀} Φ(g⁻¹ x) dμ(x) = ∫ 1_{Ω₀}(g x) Φ(x) dμ(x)`, and `g x ∈ Ω₀`
   implies `x ∈ Ω₁`: writing `x = κ s` with `κ ∈ K`, `s ∈ S`, one has
   `s = κ⁻¹ g⁻¹ (g x) ∈ K C⁻¹ Ω₀`; so this is at most `∫_{Ω₁} Φ dμ`;
3. the upper averaging bound gives `∫_{Ω₁} Φ dμ ≤ c₁ (∫_K Φ dk) μ(Ω₁)`.

Since `0 < μ(Ω₀)` and `μ(Ω₁) < ∞`, dividing by `μ(Ω₀)` gives
`B = c₀ c₁ μ(Ω₁) / μ(Ω₀)`, independent of `g ∈ C` and of `F`. For
`exists_norm_restrict_translation_le`, `G` is locally compact (it is a charted space over the
finite-dimensional `R.lieAlgebra` via `R.expChartedSpace`), the bound is applied to a Haar
measure of `G` with the Borel σ-algebra, and the `L²` norm of the restriction of a continuous
`F` is `(∫_K ‖F(k)‖² dk)^{1/2}`; the constant is `B^{1/2}`.

## Source and provenance

Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples* (Princeton,
1986), Ch. VII, §1, printed p. 168, defines the norm `‖F‖² = ∫_K ‖F(k)‖² dk` of (7.2) on the
induced picture. The bound on left translations in this norm and its proof by averaging over
`K`, which avoids the modular functions of `G` and `M A N`, are derived here from the Library's
results named above.
