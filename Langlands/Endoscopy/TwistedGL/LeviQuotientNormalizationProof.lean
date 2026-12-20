import Langlands.Endoscopy.TwistedGL.LeviQuotientNormalizationStatement
import Langlands.Endoscopy.TwistedGL.LeviTensorNormalizationProof
import Langlands.Endoscopy.TwistedGL.StandardEndomorphismProof
import Langlands.Endoscopy.TwistedGL.TemperedInductionWhittakerProof
import Langlands.Representation.RankinSelberg.WhittakerTypeEquivalence
import Langlands.Representation.Tensor.SmoothSubquotients

/-! # Uniqueness of the normalized identification on the Levi quotient -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining Whittaker

universe u v z

private theorem transport_row {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {τ : Representation ℂ G W}
    (e : ρ.Equiv τ) (U : Subgroup G) (χ : U →* ℂˣ)
    (hend : ∀ f : τ.IntertwiningMap τ, ∃! a : ℂ, ∀ x, f x = a • x)
    (hline : ∃ Ω : functionals U χ τ, Ω ≠ 0 ∧ ∀ ℓ : functionals U χ τ, ∃ a : ℂ, ℓ = a • Ω) :
    (∀ f : ρ.IntertwiningMap ρ, ∃ a : ℂ, ∀ x, f x = a • x) ∧
    ∃ Ω : functionals U χ ρ, Ω ≠ 0 ∧ ∀ ℓ : functionals U χ ρ, ∃ a : ℂ, ℓ = a • Ω := by
  constructor
  · intro f
    obtain ⟨a, ha, _⟩ := hend (e.toIntertwiningMap.comp (f.comp e.symm.toIntertwiningMap))
    refine ⟨a, fun x => e.injective ?_⟩
    have h : e (f (e.symm (e x))) = a • e x := ha (e x)
    rw [Representation.Equiv.symm_apply_apply] at h
    rw [map_smul]
    exact h
  · obtain ⟨Ω, hΩ, hspan⟩ := hline
    let L := functionalsCongr (N := U) (θ := χ) e
    refine ⟨L.symm Ω, (map_ne_zero_iff L.symm L.symm.injective).mpr hΩ, ?_⟩
    intro ℓ
    obtain ⟨a, ha⟩ := hspan (L ℓ)
    refine ⟨a, L.injective ?_⟩
    rw [map_smul, L.apply_symm_apply, ha]

set_option maxHeartbeats 1200000 in
private theorem whittaker_refinedBlocks {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
    (δ : ∀ i, Blocks.{u,max u v} F.canonicalTopologicalData (S i)) (v₀ : ∀ i, Fin (S i).length → ℝ)
    (hδ : TemperedRows F B S δ) (hv : ∀ i, Antitone (v₀ i)) :
    HasWhittakerBlocks.{u,v} F ψ B (refinedBlocks F.canonicalTopologicalData B S δ v₀) := by
  let T := F.canonicalTopologicalData
  let := T.topology
  intro i
  let s := fun j => (v₀ i j : ℂ)
  have ht : ∀ j, Representation.IsIrreducible (δ i j).representation ∧
      T.IsTempered (δ i j).representation := fun j => ⟨(hδ i j).1, (hδ i j).2.2⟩
  exact transport_row (yEquiv T (S i) (δ i) (v₀ i)) _ _
    (standardEndomorphism.{u,v} F T (B.positive i) (S i) (δ i) s ht (hv i))
    (temperedInductionWhittaker.{u,max u v} F ψ (B.positive i) (S i) (δ i) s ht)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
/-- Normalized Levi identifications agree on the quotient tensor and give
equivalent lower twisted value predicates. -/
theorem leviQuotientNormalization :
    LeviQuotientNormalizationStatement.{u,v,z} := by
  intro p hp F K hK hA c hc hcont ψ ν n hn hψ B S δ v₀ J' J q σ
  dsimp only
  intro hδ hv hq b b' hb hb'
  let T := F.canonicalTopologicalData
  let := T.topology
  let Y := refinedBlocks T B S δ v₀
  obtain ⟨h, hJ, Y', hY, a, ha, hd⟩ := hb
  obtain ⟨_, _, Y'', hY', a', ha', hd'⟩ := hb'
  have hsrc : Y' = Y'' := eq_of_heq (hY.symm.trans hY')
  subst Y''
  have ht := leviTensorNormalization.{u,v,z} F c hc hcont ψ hn hψ B Y' Y σ h hY
    (whittaker_refinedBlocks.{u,v} F ψ B S δ v₀ hδ hv) ⟨a⟩
  have haeq := (ht.2.2 a ha).2 a' ha'
  have hL : leviIdentification.{u,v,z} F c hc hcont B Y' Y σ h hY a =
      leviIdentification.{u,v,z} F c hc hcont B Y' Y σ h hY a' := by
    unfold leviIdentification
    rw [haeq]
  have hbeq : PiTensorProduct.map (fun i => (b i).toLinearMap) =
      PiTensorProduct.map (fun i => (b' i).toLinearMap) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x₁, rfl⟩ := (blockTensorCast T h hJ).surjective y
    obtain ⟨x₂, rfl⟩ := (tensorReindex (B := B.reverse) (thetaBlocks F c hc hcont B J) σ).surjective x₁
    obtain ⟨x, rfl⟩ := (thetaTensor F c hc hcont B J).surjective x₂
    change leviIdentification.{u,v,z} F c hc hcont B J' J σ h hJ b x =
      leviIdentification.{u,v,z} F c hc hcont B J' J σ h hJ b' x
    obtain ⟨w, rfl⟩ := FiniteTensor.piTensorMap_surjective (fun i => (q i).toLinearMap) hq x
    rw [← hd w, ← hd' w, hL]
  have hi : ∀ f, induceBlocks T B J' J b 0 f = induceBlocks T B J' J b' 0 f :=
    fun f => induced_ext T fun g => LinearMap.congr_fun hbeq (inducedEval f g)
  refine ⟨hbeq, fun V => ?_⟩
  constructor
  · rintro ⟨P, R, hR, hV⟩
    exact ⟨P, R, hR, fun f => (hV f).trans (hi _)⟩
  · rintro ⟨P, R, hR, hV⟩
    exact ⟨P, R, hR, fun f => (hV f).trans (hi _).symm⟩

end Langlands.Endoscopy.TwistedGL
