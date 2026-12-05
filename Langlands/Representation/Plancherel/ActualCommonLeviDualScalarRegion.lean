import Langlands.Representation.Plancherel.ActualCommonLeviRationalTensor
import Langlands.Representation.Plancherel.ContinuedIntertwiningNaturality

/-! # A common scalar region for the two dual operators of a normalized comparison -/

noncomputable section

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Plancherel.ActualCommonLeviDualScalarRegion

open Aubert.General Induction StandardIntertwining DynamicOppositeStandardIntertwining
open DynamicCommonLeviComposition DynamicCommonLeviCompact DynamicCommonLeviContinuation
open ActualCommonLeviTensor ActualCommonLeviCompactTensor ActualCommonLeviRationalTensor
open UnramifiedOperatorFamily DynamicOppositeCanonicalScalar

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable
  DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable
  DynamicCommonLeviContinuation.quotientBorel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hG : IsConnectedReductive G)
  (K : OpenSubgroup (RationalPoint F G.X))
  (hK : IsCompact (K : Set (RationalPoint F G.X)))
  (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
  (hψK : ∀ g : RationalPoint F G.X, ∃ p : parabolic ψ, ∃ k : K,
    g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
  (ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ' : Dynamic.centralizer ψ' = Dynamic.centralizer χ)
  (hψ'K : ∀ g : RationalPoint F G.X, ∃ p : parabolic ψ', ∃ k : K,
    g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
  (A : SmoothRep.{0, u, uV} ℂ (levi χ))


set_option hygiene false in
local notation "Lχ" => parameterScheme χ
set_option hygiene false in
local notation "Xχ" => unramifiedCharacters (normCharacters χ)

/-- A continuation on an open convergence region and a continuation on the full convergence
domain of the same compact integral have the same value wherever both are regular. -/
theorem continuedPair_eq_fullDomain (B : SmoothRep.{0, u, uV} ℂ (levi χ))
    (pc : ContinuedPair χ hG K hK ψ hψ hψK ψ' hψ' hψ'K B)
    (pf : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ hψ ψ' B)
      (compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K pc.modulus B))
    (z : Xχ) (hc : z ∈ pc.regularRegion) (hf : z ∈ pf.regularRegion) :
    pc.presentation.continuedOperator ⟨z, hc⟩ = pf.continuedOperator ⟨z, hf⟩ := by
  have h := rationalOperatorContinuationData_natural Lχ (parameterProjection_continuous χ)
    (parameterScheme_isConnectedReductive χ hG) pc.presentation pf
    LinearMap.id LinearMap.id pc.isOpen_region pc.nonempty_region subset_rfl
    (fun _ hx => pc.converges hx) (fun _ _ => by
      rw [LinearMap.comp_id, LinearMap.id_comp]
      rfl) ⟨z, hc, hf⟩
  simpa only [LinearMap.comp_id, LinearMap.id_comp] using h.symm

variable
  (p : ContinuedPair χ hG K hK ψ hψ hψK ψ' hψ' hψ'K A)
  (q : ContinuedPair χ hG K hK ψ' hψ' hψ'K ψ hψ hψK A.contragredient)

set_option maxHeartbeats 1600000 in
/-- **A common scalar region for the two dual operators.** Let `s` be scalar inverse data for
the pair `p`, `q` and let `O` be a nonempty open subset of their generic locus. For full-domain
continuations `p₁`, `p₂` on the smooth dual of the forward and reverse integrals, there is a
nonempty open set of parameters `y` with `y⁻¹ ∈ O`, where `p₁` and `p₂` are regular and both
round trips `p₂(y) ∘ p₁(y)` and `p₁(y) ∘ p₂(y)` are the same scalar. -/
theorem exists_dualScalarRegion
    (s : ScalarInverseData χ hG K hK ψ hψ hψK ψ' hψ' hψ'K A p q)
    {O : Set Xχ} (hO : IsOpen O) (hneO : O.Nonempty)
    (hOD : O ⊆ genericLocus χ hG K hK ψ hψ hψK ψ' hψ' hψ'K A p q)
    (p₁ : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ hψ ψ' A.contragredient)
      (compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K s.forwardDual.modulus A.contragredient))
    (p₂ : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ' hψ' ψ A.contragredient)
      (compactFamily χ hG K hK ψ' hψ' hψ'K ψ hψ hψK q.modulus A.contragredient))
    (hΩ₁ : (pairFullDomainRegion χ K hK ψ hψ ψ' A.contragredient).Nonempty)
    (hΩ₂ : (pairFullDomainRegion χ K hK ψ' hψ' ψ A.contragredient).Nonempty) :
    ∃ E : Set Xχ, IsOpen E ∧ E.Nonempty ∧ ∃ (hE₁ : E ⊆ p₁.regularRegion)
      (hE₂ : E ⊆ p₂.regularRegion), ∀ y (hy : y ∈ E), ∃ c : ℂ,
        (p₂.continuedOperator ⟨y, hE₂ hy⟩).comp (p₁.continuedOperator ⟨y, hE₁ hy⟩) =
            c • LinearMap.id ∧
          (p₁.continuedOperator ⟨y, hE₁ hy⟩).comp (p₂.continuedOperator ⟨y, hE₂ hy⟩) =
            c • LinearMap.id := by
  let hL := parameterScheme_isConnectedReductive χ hG
  let hp := parameterProjection_continuous χ
  have hden_ne {c : unramifiedRegularFunctions (normCharacters χ)} {Ω : Set Xχ}
      (hΩ : Ω.Nonempty) (hc : ∀ z : Ω, c.val z.val ≠ 0) : c ≠ 0 := by
    obtain ⟨y, hy⟩ := hΩ
    rintro rfl
    exact hc ⟨y, hy⟩ rfl
  have hd₁ : Dense p₁.regularRegion := rationalUnramifiedRegular_dense_nonzero Lχ hp hL
    p₁.denominator (hden_ne hΩ₁ p₁.denominator_nonzero)
  have hd₂ : Dense p₂.regularRegion := rationalUnramifiedRegular_dense_nonzero Lχ hp hL
    p₂.denominator (hden_ne hΩ₂ p₂.denominator_nonzero)
  have hinv : Continuous (fun y : Xχ => y⁻¹) := continuous_inv
  let E : Set Xχ := ((fun y : Xχ => y⁻¹) ⁻¹' O ∩ p₁.regularRegion) ∩ p₂.regularRegion
  have hE : IsOpen E :=
    ((hO.preimage hinv).inter p₁.regularRegion_isOpen).inter p₂.regularRegion_isOpen
  have hneE : E.Nonempty := by
    have h1 : ((fun y : Xχ => y⁻¹) ⁻¹' O).Nonempty := by
      obtain ⟨z, hz⟩ := hneO
      exact ⟨z⁻¹, by simpa using hz⟩
    have h2 := hd₁.inter_open_nonempty _ (hO.preimage hinv) h1
    exact hd₂.inter_open_nonempty _ ((hO.preimage hinv).inter p₁.regularRegion_isOpen) h2
  refine ⟨E, hE, hneE, fun y hy => hy.1.2, fun y hy => hy.2, fun y hy => ?_⟩
  let z : genericLocus χ hG K hK ψ hψ hψK ψ' hψ' hψ'K A p q := ⟨y⁻¹, hOD hy.1.1⟩
  have hzy : z.val⁻¹ = y := inv_inv y
  refine ⟨s.scalarNumerator.val z.val / s.scalarDenominator.val z.val, ?_, ?_⟩
  · have hfd : y ∈ s.forwardDual.regularRegion := hzy ▸ s.forward_regular z
    have hq : y ∈ q.regularRegion := hzy ▸ z.property.choose.2
    have e₁ := continuedPair_eq_fullDomain χ hG K hK ψ hψ hψK ψ' hψ' hψ'K A.contragredient
      s.forwardDual p₁ y hfd hy.1.2
    have e₂ := continuedPair_eq_fullDomain χ hG K hK ψ' hψ' hψ'K ψ hψ hψK A.contragredient
      q p₂ y hq hy.2
    have hrf := s.reverse_forward z
    rw [← e₁, ← e₂]
    convert hrf using 3 <;> simp [hzy]
  · have hfd : y ∈ s.forwardDual.regularRegion := hzy ▸ s.forward_regular z
    have hq : y ∈ q.regularRegion := hzy ▸ z.property.choose.2
    have e₁ := continuedPair_eq_fullDomain χ hG K hK ψ hψ hψK ψ' hψ' hψ'K A.contragredient
      s.forwardDual p₁ y hfd hy.1.2
    have e₂ := continuedPair_eq_fullDomain χ hG K hK ψ' hψ' hψ'K ψ hψ hψK A.contragredient
      q p₂ y hq hy.2
    have hfr := s.forward_reverse z
    rw [← e₁, ← e₂]
    convert hfr using 3 <;> simp [hzy]

end Langlands.Plancherel.ActualCommonLeviDualScalarRegion
