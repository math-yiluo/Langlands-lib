import Langlands.Geometry.Building.UnramifiedDepth.Finite.LiftMatch
import Langlands.Geometry.Building.TameDescent.FixedPointEmbeddingProperties
import Langlands.Geometry.Building.KPMoyPrasadUnramifiedLiftTransportProof
import Langlands.Geometry.Building.ApartmentQuotientSegment

/-! # Restriction of a semilinear chart comparison to the unramified lift -/

noncomputable section

universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.Geometry.Building Langlands.Geometry.Building.UnramifiedBuildingDescent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 100000

namespace Langlands.Endoscopy.Weighted.Facet.GaloisTransport

variable {l : Type u} [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l]
  {H : GroupScheme (Spec (CommRingCat.of l))} [IsAffineHom H.X.hom]
  {P : ParahoricBuildingData H} {t : P.UnramifiedComparisonTorus} (A : t.ApartmentLift)

local notation "K" => inertiaFixedField l
local notation "U" => baseChanged l (inertiaFixedField l) H

open private exists_affineLift from
  Langlands.Geometry.Building.KPMoyPrasadUnramifiedLiftTransportProof

/-- Equality on vertices suffices for two affine maps to translated upper apartments. -/
private theorem chart_eq_of_vertices
    (hΨ : AffineRootSystem.IsAffineRootSystemWithRankZero P.affineRoots)
    (p q : rationalPoints U) (a b : P.Apartment →ᵃ[ℝ] A.buildingData.Apartment)
    (hv : ∀ x, AffineRootSystem.IsVertex P.affineRoots x →
      p • A.buildingData.apartmentMap (a x) = q • A.buildingData.apartmentMap (b x))
    (x : P.Apartment) :
    p • A.buildingData.apartmentMap (a x) = q • A.buildingData.apartmentMap (b x) := by
  let : Fintype (relativeRoots P.i) := P.toValuationBuildingData.metricRootFintype
  let := RootTranslationMetric.normedAddCommGroup P.i
  let := RootTranslationMetric.normedSpace P.i
  have := RootTranslationMetric.finiteDimensional P.i
  refine AffineRootSystem.forall_of_isVertex_of_lineMap hΨ
    (fun z => p • A.buildingData.apartmentMap (a z) = q • A.buildingData.apartmentMap (b z))
    hv ?_ x
  intro u v hu hv s hs ht
  rw [a.apply_lineMap, b.apply_lineMap]
  apply inv_smul_eq_iff.mp
  rw [← mul_smul]
  exact A.buildingData.apartment.smul_apartmentMap_lineMap_of_two_eq
    A.buildingData.isConnectedReductive A.buildingData.isMaximalSplitTorus _ _ _ _ _
    (by rw [mul_smul, hu, inv_smul_smul]) (by rw [mul_smul, hv, inv_smul_smul]) hs ht

/-- Every lifted point has a lifted preimage under an upper chart comparison
intertwining the coefficient actions. -/
private theorem lift_range
    {θ : rationalPoints U →* rationalPoints U} {c : rationalPoints U}
    {a : A.buildingData.Apartment ≃ᵃ[ℝ] A.buildingData.Apartment}
    {E : A.buildingData.ReducedBuilding ≃ A.buildingData.ReducedBuilding}
    (hθ : Function.Surjective θ)
    (τ : (K ≃ₐ[l] K) → (K ≃ₐ[l] K))
    (ht : ∀ (σ : K ≃ₐ[l] K) (z : rationalPoints U), θ (rationalConjugate l K H σ z) =
      rationalConjugate l K H (τ σ) (θ z))
    (hE : A.buildingData.apartment.IsChartIso A.buildingData.apartment θ c a E)
    (φ : rationalPoints H ≃* rationalPoints H)
    (hφ : ∀ g, θ (rationalExtend l K H g) = rationalExtend l K H (φ g))
    (y : P.ReducedBuilding) : ∃ z, E (A.buildingMap z) = A.buildingMap y := by
  obtain ⟨g, x, rfl⟩ := P.toValuationBuildingData.exists_smul_apartmentMap y
  obtain ⟨q, w, hw⟩ := exists_translated_liftPoint_of_chartIso A A θ hθ τ ht hE x
  refine ⟨(φ.symm g * q) • P.apartmentMap w, ?_⟩
  have he (u : rationalPoints U) : E (u • A.buildingData.apartmentMap (A.e w)) =
      θ u • E (A.buildingData.apartmentMap (A.e w)) := by
    have h := hE.map_smul_apartmentMap 1 (A.e w)
    simp only [one_smul, map_one, one_mul] at h
    rw [h, hE.map_smul_apartmentMap, mul_smul]
  rw [A.buildingMap_smul, A.buildingMap_smul, A.buildingMap_apartmentMap,
    A.buildingMap_apartmentMap, he, map_mul, map_mul, mul_smul, hw, hφ, φ.apply_symm_apply]

/-- An upper chart comparison compatible with coefficient conjugation restricts on
the unramified lift to the given semilinear building isomorphism. -/
theorem intertwines_lift
    {θ : rationalPoints U →* rationalPoints U} {c : rationalPoints U}
    {a : A.buildingData.Apartment ≃ᵃ[ℝ] A.buildingData.Apartment}
    {E : A.buildingData.ReducedBuilding ≃ A.buildingData.ReducedBuilding}
    (hcommon : P.apartment.HasCommonApartments)
    (hΨ : AffineRootSystem.IsAffineRootSystemWithRankZero P.affineRoots)
    (hθ : Function.Surjective θ)
    (τ : (K ≃ₐ[l] K) → (K ≃ₐ[l] K))
    (ht : ∀ (σ : K ≃ₐ[l] K) (z : rationalPoints U), θ (rationalConjugate l K H σ z) =
      rationalConjugate l K H (τ σ) (θ z))
    (hE : A.buildingData.apartment.IsChartIso A.buildingData.apartment θ c a E)
    (φ : rationalPoints H ≃* rationalPoints H)
    (hφ : ∀ g, θ (rationalExtend l K H g) = rationalExtend l K H (φ g))
    (Φ : Equiv.Perm P.ReducedBuilding)
    (hΦ : P.toValuationBuildingData.IsEquivariantBuildingIso P.toValuationBuildingData
      φ.toMonoidHom Φ) (y : P.ReducedBuilding) : E (A.buildingMap y) = A.buildingMap (Φ y) := by
  have hmap (g : rationalPoints H) (z : P.ReducedBuilding) :
      Φ (g • z) = φ g • Φ z := hΦ.2 g z
  have he (g : rationalPoints H) (z : P.ReducedBuilding) :
      E (A.buildingMap (g • z)) = rationalExtend l K H (φ g) • E (A.buildingMap z) := by
    obtain ⟨u, w, rfl⟩ := P.toValuationBuildingData.exists_smul_apartmentMap z
    rw [← mul_smul, A.buildingMap_smul, A.buildingMap_smul, A.buildingMap_apartmentMap,
      hE.map_smul_apartmentMap, hE.map_smul_apartmentMap, map_mul, map_mul, hφ, mul_assoc, mul_smul]
  have hv (x : P.Apartment) (hx : AffineRootSystem.IsVertex P.affineRoots x) :
      E (A.buildingMap (P.apartmentMap x)) = A.buildingMap (Φ (P.apartmentMap x)) := by
    obtain ⟨z, hz⟩ := lift_range A hθ τ ht hE φ hφ (Φ (P.apartmentMap x))
    have hzx : z = P.apartmentMap x := by
      apply P.apartment.eq_of_vertex_of_fixed_by_sharpFixer_of_commonApartments
        P.isConnectedReductive P.isMaximalSplitTorus hcommon hx
      intro g hg
      have hgx := P.mem_fixer.mp (P.sharpFixer_le_fixer x hg)
      apply A.buildingMap_injective
      apply E.injective
      rw [he, hz, ← A.buildingMap_smul, ← hmap, hgx]
    exact hzx ▸ hz
  obtain ⟨g, w, rfl⟩ := P.toValuationBuildingData.exists_smul_apartmentMap y
  rw [he, hmap, A.buildingMap_smul]
  congr 1
  obtain ⟨q, d, hd⟩ := hΦ.1.exists_affineEquiv 1
  simp only [ValuationBuildingData.translatedApartmentMap_one] at hd
  obtain ⟨b, hb⟩ := exists_affineLift A
  have hu (v : P.Apartment) : E (A.buildingMap (P.apartmentMap v)) =
      c • A.buildingData.apartmentMap ((a.toAffineMap.comp b) v) := by
    rw [A.buildingMap_apartmentMap, AffineMap.comp_apply, hb]
    have h := hE.map_smul_apartmentMap 1 (A.e v)
    simp only [one_smul, map_one, one_mul] at h
    exact h
  have hl (v : P.Apartment) : A.buildingMap (Φ (P.apartmentMap v)) =
      rationalExtend l K H q • A.buildingData.apartmentMap ((b.comp d.toAffineMap) v) := by
    rw [hd]
    change A.buildingMap (q • P.apartmentMap (d v)) = _
    rw [A.buildingMap_smul, A.buildingMap_apartmentMap, AffineMap.comp_apply, hb]
    rfl
  rw [hu, hl]
  exact chart_eq_of_vertices A hΨ _ _ _ _ (fun v hv' =>
    (hu v).symm.trans ((hv v hv').trans (hl v))) w

end Langlands.Endoscopy.Weighted.Facet.GaloisTransport
