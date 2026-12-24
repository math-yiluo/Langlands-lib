import Langlands.Geometry.Building.Link.Star
import Langlands.Geometry.Building.ApartmentConjugacyFixingIntersectionProof
import Langlands.Geometry.Building.BuildingFacetClosure

/-! # The link atlas on the reduced valuation building -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Set
open scoped Pointwise CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building.Link
open AffineRootSystem

/-- Every element of the vector Weyl group lifts to the affine Weyl group. -/
theorem lift_weyl {V A : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    {Ψ : Set (A →ᵃ[ℝ] ℝ)} {w : V ≃ₗ[ℝ] V} (hw : w ∈ derivativeWeylGroup Ψ) :
    ∃ e ∈ affineWeylGroup Ψ, e.linear = w := by
  suffices derivativeWeylGroup Ψ ≤ (affineWeylGroup Ψ).map AffineEquiv.linearHom from this hw
  apply (Subgroup.closure_le _).2
  rintro _ ⟨ψ, hψ, v, hv, rfl⟩
  exact ⟨affineReflection ψ hv.1, affineReflection_mem_affineWeylGroup hψ hv, rfl⟩

namespace Reduced

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {D : KPBuildingDatum G} (h : D.SatisfiesGroupAxioms)

open ValuationBuildingData
attribute [local instance] metricRootFintype RootTranslationMetric.normedAddCommGroup
  RootTranslationMetric.normedSpace RootTranslationMetric.innerProductSpace
  apartmentMetricSpace apartmentNormedAddTorsor RootTranslationMetric.finiteDimensional

/-- The actual common-apartment distance has the retractions needed for metric gluing. -/
theorem distance : D.base.toValuationBuildingData.IsRetractionBuildingDistance
    (D.base.toValuationBuildingData.buildingDist D.realization h.building.isBuilding) := by
  have hD := h.affineRootSystem.apartmentAxioms
  have hA := h.affineRootSystem.compatibleApartmentFacets
  have hN := h.building.normalizerApartmentStabilizer
  have hK := h.building.isBuilding
  have hΨ := hD.isAffineRootSystem_affineRoots.isLocallyFiniteReflectionArrangement
  obtain ⟨y, hy, -⟩ := hΨ.exists_regularPoint_closure (Classical.arbitrary D.base.Apartment)
  obtain ⟨W, _, π, Sgen, hTy⟩ := h.titsSystem _ ⟨y, hy, rfl⟩
  exact { smul := D.base.buildingDist_smul hD hN hA hTy D.realization hK
          apartmentMap := D.base.buildingDist_apartmentMap hD hN hA hTy D.realization hK
          exists_retraction := D.base.exists_apartmentRetraction
            (D.realization.hasCommonApartmentWith_of_isBuilding hK) hD hN hA h.titsSystem
            (D.base.buildingDist_translatedApartmentMap hD hN hA hTy D.realization hK) }

/-- The root-coordinate metric on the reduced KP quotient. -/
abbrev metric : MetricSpace D.base.ReducedBuilding :=
  ((distance h).isRetractionGluedDistance
    (D.realization.hasCommonApartmentWith_of_isBuilding h.building.isBuilding)).metricSpace

theorem complete : letI := metric h; CompleteSpace D.base.ReducedBuilding := by
  let := metric h
  let : IsIsometricSMul (rationalPoints G) D.base.ReducedBuilding :=
    ⟨fun g => Isometry.of_dist_eq ((distance h).smul g)⟩
  exact completeSpace_of_isometry_apartmentMap_of_satisfiesApartmentAxioms
    (D.realization.hasCommonApartmentWith_of_isBuilding h.building.isBuilding)
    h.affineRootSystem.apartmentAxioms (Isometry.of_dist_eq (distance h).apartmentMap)

include h in
theorem weyl_normalizer {w : TranslationSpace D.base.i ≃ₗ[ℝ] TranslationSpace D.base.i}
    (hw : w ∈ derivativeWeylGroup D.base.affineRoots) :
    ∃ n : normalizerPoints D.base.i, translationAction D.base.i n = w := by
  obtain ⟨e, he, rfl⟩ := lift_weyl hw
  obtain ⟨n, hn⟩ := h.affineRootSystem.apartmentAxioms.affineWeylGroup_le_range he
  exact ⟨n, congrArg AffineEquiv.linear hn⟩

include h in
theorem change (g k : rationalPoints G) :
    ∃ e ∈ extendedAffineWeylGroup D.base.affineRoots, ∀ a b,
      D.base.translatedApartmentMap g a = D.base.translatedApartmentMap k b → e a = b := by
  let B := D.base.toValuationBuildingData
  obtain ⟨q, _, hq, hfix⟩ := apartmentConjugacyFixingIntersection F G D.base
    D.realization D.splitting h.building h.boundedSubgroups h.affineStructure
    h.affineRootSystem.rootReflections h.affineRootSystem.apartmentAxioms
    h.affineRootSystem.compatibleApartmentFacets h.titsSystem
    (g • B.apartmentImage) (k • B.apartmentImage) ⟨g, rfl⟩ ⟨k, rfl⟩
  have hn : k⁻¹ * (q * g) ∈ normalizerPoints B.i := by
    apply B.hasNormalizerApartmentStabilizer_iff.mp h.building.normalizerApartmentStabilizer
    rw [mul_smul, mul_smul, hq, inv_smul_smul]
  let n : normalizerPoints B.i := ⟨_, hn⟩
  refine ⟨B.normalizerAction n, h.affineRootSystem.apartmentAxioms.range_le_extendedAffineWeylGroup
    ⟨n, rfl⟩, fun a b hab => ?_⟩
  change g • B.apartmentMap a = k • B.apartmentMap b at hab
  have hmem : g • B.apartmentMap a ∈ g • B.apartmentImage ∩ k • B.apartmentImage :=
    ⟨Set.smul_mem_smul_set ⟨a, rfl⟩, hab.symm ▸ Set.smul_mem_smul_set ⟨b, rfl⟩⟩
  apply h.affineRootSystem.compatibleApartmentFacets.injective
  change B.apartmentMap (n • a) = B.apartmentMap b
  rw [← B.normalizer_smul_apartmentMap]
  change (k⁻¹ * (q * g)) • B.apartmentMap a = B.apartmentMap b
  rw [mul_smul, mul_smul, hfix _ hmem, hab, inv_smul_smul]

include h in
theorem subcomplex (g k : rationalPoints G) (a : D.base.Apartment)
    (ha : D.base.translatedApartmentMap g a ∈ range (D.base.translatedApartmentMap k)) :
    ∀ b ∈ facetClosure D.base.affineRoots a,
      D.base.translatedApartmentMap g b ∈ range (D.base.translatedApartmentMap k) := by
  let B := D.base.toValuationBuildingData
  have hD := h.affineRootSystem.apartmentAxioms
  rw [range_translatedApartmentMap] at ha
  have hs := B.buildingFacetClosure_subset_apartment hD
    (B.buildingFacetAt (B.translatedApartmentMap g a)) k
    (ValuationBuildingData.IsFacet.subset_apartment_of_mem B
      h.affineRootSystem.compatibleApartmentFacets (B.buildingFacetAt _).property
      ⟨k, rfl⟩ (B.mem_buildingFacetAt _) ha)
  rw [B.buildingFacetClosure_at_translatedApartmentMap hD] at hs
  intro b hb
  rw [range_translatedApartmentMap]
  exact hs ⟨b, hb, rfl⟩

/-- The charts are precisely rational translates of the original apartment. -/
def atlas : letI := metric h; Atlas (TranslationSpace D.base.i) D.base.Apartment
    D.base.ReducedBuilding (rationalPoints G) := by
  letI := metric h
  exact {
    roots := D.base.affineRoots
    arrangement := h.affineRootSystem.apartmentAxioms.isAffineRootSystem_affineRoots.isLocallyFiniteReflectionArrangement
    invariant := by
      intro w hw v
      obtain ⟨n, rfl⟩ := weyl_normalizer h hw
      exact RootTranslationMetric.norm_translationAction _ n v
    chart := D.base.translatedApartmentMap
    isometry := fun g => Isometry.of_dist_eq ((distance h).smul_apartmentMap g)
    common := by
      intro y z
      obtain ⟨_, ⟨g, rfl⟩, hy, hz⟩ := D.realization.exists_isApartment_mem_mem h.building.isBuilding y z
      exact ⟨g, by rw [range_translatedApartmentMap]; exact hy, by rw [range_translatedApartmentMap]; exact hz⟩
    change := change h
    subcomplex := subcomplex h
    npc := ((distance h).isRetractionGluedDistance
      (D.realization.hasCommonApartmentWith_of_isBuilding h.building.isBuilding)).isNonpositivelyCurved }

/-- The full fan specializes to all relative root forms. -/
theorem derivatives : letI := metric h; derivativeRoots (atlas h).roots = range (rootForm D.base.i) :=
  h.affineRootSystem.apartmentAxioms.derivativeRoots_affineRoots

theorem apartment_iff (Y : Set D.base.ReducedBuilding) :
    letI := metric h; D.base.IsApartment Y ↔ ∃ g, Y = range ((atlas h).chart g) := by
  let := metric h
  change (∃ g : rationalPoints G, Y = g • D.base.apartmentImage) ↔
    ∃ g, Y = range (D.base.translatedApartmentMap g)
  simp only [range_translatedApartmentMap]

theorem below_iff (u v : TranslationSpace D.base.i) :
    letI := metric h; Below (derivativeRoots (atlas h).roots) u v ↔
      ∀ α : relativeRoots D.base.i, SignType.sign (rootForm D.base.i α u) = 0 ∨
        SignType.sign (rootForm D.base.i α u) = SignType.sign (rootForm D.base.i α v) := by
  let := metric h
  rw [derivatives]
  simp only [Below, Set.forall_mem_range]

theorem common (x : D.base.ReducedBuilding) :
    letI := metric h; ∀ p q : Direction x, ∃ (c : (atlas h).Based x)
      (u v : Sphere (TranslationSpace D.base.i)), c.dir u = p ∧ c.dir v = q := by
  let := metric h
  exact (atlas h).common_dir

theorem no_directions (h0 : relativeRoots D.base.i = ∅) (x : D.base.ReducedBuilding) :
    letI := metric h; IsEmpty (Direction x) := by
  let := metric h
  let : Subsingleton (TranslationSpace D.base.i) :=
    Submodule.Quotient.subsingleton_iff.2 <| eq_top_iff.2 fun v _ =>
      mem_rootAnnihilator.2 fun a ha => absurd ha (h0 ▸ Set.notMem_empty a)
  exact (atlas h).empty_of_rank_zero x

end Reduced
end Langlands.Geometry.Building.Link
