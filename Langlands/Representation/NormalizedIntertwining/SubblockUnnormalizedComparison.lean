import Langlands.Representation.NormalizedIntertwining.SubblockIntegralNaturality
import Langlands.Representation.NormalizedIntertwining.PresentationUniqueness

/-!
# Unnormalized operators and blockwise induced maps

Composing a rational family with induced maps whose compact-chart maps do not depend on
the parameter gives a rational family with the same denominator. The unnormalized
operators `M(σ, π, ·)` and `M(σ, π', ·)` agree through the blockwise induced maps
`I(π, s) → I(π', s)` in the chamber where both integrals converge, so their cleared
numerators agree at every parameter by the identity theorem.
-/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData} {N : ℕ}

namespace RationalFamily

variable {ι : Type} [Fintype ι] {B₀ B₁ B₂ : BlockShape N}
  {π₀ : Blocks.{uF, uV} T B₀} {π₁ : Blocks.{uF, uV} T B₁} {π₂ : Blocks.{uF, uV} T B₂}
  {θ₀ : (ι → ℂ) → Fin B₀.length → ℂ} {θ₁ : (ι → ℂ) → Fin B₁.length → ℂ}
  {θ₂ : (ι → ℂ) → Fin B₂.length → ℂ}

/-- Postcomposition with maps whose compact-chart map is constant, keeping the denominator. -/
def postcompChart (P : RationalFamily π₀ π₁ θ₀ θ₁)
    (E : ∀ t, InducedMap T B₁ π₁ (θ₁ t) π₂ (θ₂ t))
    (e : CompactChart T B₁ π₁ →ₗ[ℂ] CompactChart T B₂ π₂)
    (he : ∀ t f, compactRestriction (E t f) = e (compactRestriction f)) :
    RationalFamily π₀ π₂ θ₀ θ₂ where
  den := P.den
  den_ne_zero := P.den_ne_zero
  chartNumerator χ := e.comp (P.chartNumerator χ)
  chartNumerator_polynomial := by
    let := T.topology
    exact P.chartNumerator_polynomial.postcomp e
  num t := (E t).comp (P.num t)
  chart t f := by
    change compactRestriction (E t (P.num t f)) = e (P.chartNumerator _ (compactRestriction f))
    rw [he, P.chart]

/-- Precomposition with maps whose compact-chart map is constant, keeping the denominator. -/
def precompChart (P : RationalFamily π₁ π₂ θ₁ θ₂)
    (D : ∀ t, InducedMap T B₀ π₀ (θ₀ t) π₁ (θ₁ t))
    (d : CompactChart T B₀ π₀ →ₗ[ℂ] CompactChart T B₁ π₁)
    (hd : ∀ t f, compactRestriction (D t f) = d (compactRestriction f)) :
    RationalFamily π₀ π₂ θ₀ θ₂ where
  den := P.den
  den_ne_zero := P.den_ne_zero
  chartNumerator χ := (P.chartNumerator χ).comp d
  chartNumerator_polynomial := by
    let := T.topology
    exact P.chartNumerator_polynomial.precomp d
  num t := (P.num t).comp (D t)
  chart t f := by
    change compactRestriction (P.num t (D t f)) = P.chartNumerator _ (d (compactRestriction f))
    rw [P.chart, hd]

end RationalFamily

variable {B : BlockShape N}

set_option maxHeartbeats 1000000 in
/-- The unnormalized operators of `π` and `π'` agree through blockwise induced maps,
as an identity of cleared numerators at every parameter. -/
theorem unnormalized_inducedBlockMap_cross_eq [MeasurableSpace F.Carrier] {μ : Measure F.Carrier}
    (σ : Equiv.Perm (Fin B.length)) {π π' : Blocks.{uF, uV} T B}
    (a : ∀ i, letI := T.topology; (π i).representation.IntertwiningMap (π' i).representation)
    {U : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {U' : RationalFamily π' (permutedBlocks σ π') id (permutedParameter σ)} :
    letI := T.topology
    ∀ [BorelSpace F.Carrier],
      IsUnnormalizedPresentation μ σ π U → IsUnnormalizedPresentation μ σ π' U' →
      ∀ t, U'.denAt t • (inducedBlockMap (B := permutedShape B σ) (π := permutedBlocks σ π)
          (π' := permutedBlocks σ π') (fun i => a (σ⁻¹ i)) (permutedParameter σ t)).comp
            (U.num t) =
        U.denAt t • (U'.num t).comp (inducedBlockMap a t) := by
  let := T.topology
  intro _ hU hU'
  let R₁ := U.postcompChart
    (fun t => inducedBlockMap (B := permutedShape B σ) (π := permutedBlocks σ π)
      (π' := permutedBlocks σ π') (fun i => a (σ⁻¹ i)) (permutedParameter σ t))
    (compactBlockMap (B := permutedShape B σ) (π := permutedBlocks σ π)
      (π' := permutedBlocks σ π') (fun i => a (σ⁻¹ i)))
    (fun t f => compactRestriction_inducedBlockMap _ _ f)
  let R₂ := U'.precompChart (fun t => inducedBlockMap a t) (compactBlockMap a)
    (fun t f => compactRestriction_inducedBlockMap _ _ f)
  obtain ⟨c, hc⟩ := hU
  obtain ⟨c', hc'⟩ := hU'
  obtain ⟨s₀, hs₀⟩ := exists_inversionChamber σ (max c c')
  have hnhds := (isOpen_inversionChamber σ (max c c')).mem_nhds hs₀
  have h := R₁.cross_eq_of_eventuallyEq R₂ (t₀ := s₀) (by
    filter_upwards [hnhds] with t ht
    have ht₁ := hc t fun ij hij => lt_of_le_of_lt (le_max_left _ _) (ht ij hij)
    have ht₂ := hc' t fun ij hij => lt_of_le_of_lt (le_max_right _ _) (ht ij hij)
    refine ⟨ht₁.1, ht₂.1, ?_⟩
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    have hN := intertwiningIntegral_inducedBlockMap μ σ a t ht₁.2 ht₂.2 f
    change (U.denAt t)⁻¹ • inducedBlockMap (B := permutedShape B σ) (π := permutedBlocks σ π)
        (π' := permutedBlocks σ π') (fun i => a (σ⁻¹ i)) (permutedParameter σ t) (U.num t f) =
      (U'.denAt t)⁻¹ • U'.num t (inducedBlockMap a t f)
    have hv : U.value t f = (U.denAt t)⁻¹ • U.num t f := rfl
    have hv' : U'.value t (inducedBlockMap a t f) =
        (U'.denAt t)⁻¹ • U'.num t (inducedBlockMap a t f) := rfl
    rw [← hv', hN, hv, map_smul])
  intro t
  exact h t

end Langlands.NormalizedIntertwining
