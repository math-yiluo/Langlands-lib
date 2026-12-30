import Langlands.Endoscopy.Weighted.FacetGaloisCoefficients
import Langlands.Endoscopy.Weighted.FacetGaloisTower
import Langlands.Endoscopy.Weighted.FacetGaloisLift
import Langlands.Geometry.Building.UnramifiedDepth.Finite.ChartTranslation
import Langlands.Geometry.Building.UnramifiedDepth.Finite.ScalarExtensionMaps
import Langlands.Geometry.Building.KPMoyPrasadLieAdjointCompatibleProof
import Langlands.Geometry.Building.KPMoyPrasadProductLift

/-! # Semilinear transport of the apartment lattices at nonnegative depths -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel NNReal
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalField Langlands.LocalGalois.Separable Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 100000

namespace Langlands.Endoscopy.Weighted.Facet.GaloisTransport

variable {l : Type u} [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l]

local notation "K" => inertiaFixedField l
local notation "O" => fixedFieldIntegers l
local notation "Ω" => SeparableClosure l

attribute [local instance high] GenericLie.baseChange_isAffineHom

section Lift

variable {H : GroupScheme (Spec (CommRingCat.of l))} [IsAffineHom H.X.hom]
  {P : ParahoricBuildingData H} {t : P.UnramifiedComparisonTorus} (A : t.ApartmentLift)
local notation "U" => baseChanged l (inertiaFixedField l) H

private theorem extend_adjoint (q : rationalPoints H) (Y : GenericLie 𝒪[l] H) :
    GenericLie.baseChangeMap 𝒪[l] O K H (GenericLie.adjoint 𝒪[l] q Y) =
      GenericLie.map O ((U).innerIso (rationalExtend l K H q)).hom
        (GenericLie.baseChangeMap 𝒪[l] O K H Y) := by
  rw [← GenericLie.map_innerIso, GenericLie.baseChangeMap_target, baseChange_innerIso_hom,
    ← rationalExtend_eq_baseChangeBasePoint]

/-- Test upstairs at the lifted points. The inner automorphism returns the
translated image of the source point to the upper base apartment. -/
private theorem compare_lifts [Algebra (inertiaFixedField l) (inertiaFixedField l)]
    (hcommon : P.apartment.HasCommonApartments)
    (hΨ : AffineRootSystem.IsAffineRootSystemWithRankZero P.affineRoots)
    (g : baseChanged K K U ≅ U) (hbij : Function.Bijective (algebraMap K K))
    (horder : ∀ t : Kˣ, IntegerValuation.order (MaximalUnramified.valuation l)
      (Units.map (algebraMap K K).toMonoidHom t) = IntegerValuation.order (MaximalUnramified.valuation l) t)
    (f : Ω ≃+* Ω) (he : (algebraMap K Ω).comp (algebraMap K K) = f.toRingHom.comp (algebraMap K Ω))
    (hval : ∀ z, algebraicExtensionAddValuation l Ω (f z) = algebraicExtensionAddValuation l Ω z)
    (τ : (K ≃ₐ[l] K) → (K ≃ₐ[l] K))
    (ht : ∀ δ z, scalarExtensionPointMap g (rationalConjugate l K H δ z) =
      rationalConjugate l K H (τ δ) (scalarExtensionPointMap g z))
    (φ : rationalPoints H ≃* rationalPoints H)
    (hφ : ∀ u, scalarExtensionPointMap g (rationalExtend l K H u) = rationalExtend l K H (φ u))
    (Φ : Equiv.Perm P.ReducedBuilding)
    (hΦ : P.toValuationBuildingData.IsEquivariantBuildingIso P.toValuationBuildingData
      φ.toMonoidHom Φ)
    (x y : P.Apartment) (q : rationalPoints H) (hxy : Φ (P.apartmentMap x) = q • P.apartmentMap y)
    (X Y : GenericLie 𝒪[l] H)
    (hY : scalarExtensionLieMap g O O (GenericLie.baseChangeMap 𝒪[l] O K H X) = GenericLie.baseChangeMap 𝒪[l] O K H Y)
    (r : ℝ≥0) :
    GenericLie.baseChangeMap 𝒪[l] O K H X ∈
      A.buildingData.moyPrasadDepthLie A.centralizer_isTorus (A.e x) r ↔
    GenericLie.baseChangeMap 𝒪[l] O K H (GenericLie.adjoint 𝒪[l] q⁻¹ Y) ∈
      A.buildingData.moyPrasadDepthLie A.centralizer_isTorus (A.e y) r := by
  have hν : ∃ z : Kˣ, IntegerValuation.order (MaximalUnramified.valuation l) z ≠ 0 := by
    obtain ⟨z, hz⟩ := MaximalUnramified.exists_order_eq_one l
    exact ⟨z, hz.trans_ne one_ne_zero⟩
  obtain ⟨c, _, a, E, _, hE⟩ := A.buildingData.exists_chartIso_of_fieldIso
    A.buildingData g hbij horder hν
  have hpt := intertwines_lift A hcommon hΨ (scalarExtensionPointMap_bijective g hbij).2
    τ ht hE φ hφ Φ hΦ (P.apartmentMap x)
  rw [hxy, A.buildingMap_smul, A.buildingMap_apartmentMap, A.buildingMap_apartmentMap] at hpt
  have hp : rationalExtend l K H q⁻¹ • E (A.buildingData.apartmentMap (A.e x)) =
      A.buildingData.apartmentMap (A.e y) := by
    rw [hpt, map_inv, inv_smul_smul]
  have hLie := (A.buildingData.map_depth_of_translated_chartIso A.buildingData g hbij horder
    f he hval A.centralizer_isTorus A.centralizer_isTorus hE _ _ _ hp r).2
    (GenericLie.baseChangeMap 𝒪[l] O K H X)
  rw [Iso.trans_hom, GenericLie.map_comp, ← scalarExtensionLieMap_apply, hY, ← extend_adjoint] at hLie
  exact hLie.symm

end Lift

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Algebra F l] [FiniteDimensional F l]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]

local notation "H" => baseChanged F l G

/-- The apartment comparison for `G_l` at nonnegative depth, including the
translation needed to express the image in the base apartment. -/
theorem apartment_depth (hval : IsValuationExtension F l)
    (P : ParahoricBuildingData H) (hP : P.SatisfiesApartmentAxioms)
    (hcommon : P.apartment.HasCommonApartments)
    (σ : l ≃ₐ[F] l) (Φ : Equiv.Perm P.ReducedBuilding)
    (hΦ : P.toValuationBuildingData.IsEquivariantBuildingIso P.toValuationBuildingData
      (rationalConjugate F l G σ).toMonoidHom Φ)
    (x y : P.Apartment) (q : rationalPoints H) (hxy : Φ (P.apartmentMap x) = q • P.apartmentMap y)
    (r : ℝ≥0) (X : GenericLie 𝒪[l] H) :
    X ∈ (P.lieFiltrationData centralizerModel affineRootGroupModel minimalCongruentOrder hP).lieFiltration x r ↔
    GenericLie.adjoint 𝒪[l] q⁻¹ (genericLieCoefficientAction G σ X) ∈
      (P.lieFiltrationData centralizerModel affineRootGroupModel minimalCongruentOrder hP).lieFiltration y r := by
  let A := P.unramifiedApartmentLift.2
  have hm := minimalCongruentCentralizerOrder l H P
  have hspan := fun v => moyPrasadLieSpan l H P moyPrasadModel centralizerModel
    affineRootGroupModel minimalCongruentOrder hP hm v
  have htest := fun v => P.baseChangeMap_mem_moyPrasadDepthLie_inLift_iff
    moyPrasadModel hP hm v moyPrasadUnramifiedLiftTransport A r
  rw [← hspan, ← hspan, ← htest, ← htest]
  let : Algebra F K := ((algebraMap l K).comp (algebraMap F l)).toAlgebra
  let : IsScalarTower F l K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨e, f, hs, hv, he, hf⟩ := lift_automorphism hval σ
  let alg : Algebra K K := e.toRingHom.toAlgebra
  let : @IsScalarTower F K K inferInstance alg.toSMul inferInstance :=
    IsScalarTower.of_algebraMap_eq fun z => (e.commutes z).symm
  obtain ⟨g, τ, ht, hφ, hd⟩ := exists_upper_iso G 𝒪[l] O σ e hs (fun _ => rfl)
  have hord (u : Kˣ) : IntegerValuation.order (MaximalUnramified.valuation l)
      (Units.map (algebraMap K K).toMonoidHom u) = IntegerValuation.order (MaximalUnramified.valuation l) u := by
    unfold IntegerValuation.order
    rw [IntegerValuation.orderUnits_toAdd, IntegerValuation.orderUnits_toAdd]
    change (((-WithZero.log (MaximalUnramified.valuation l (e (u : K)))) : ℤ) : ℝ) = _
    rw [hv]
  exact compare_lifts A hcommon hP.isAffineRootSystem_affineRoots g e.bijective hord f he hf τ ht
    (rationalConjugate F l G σ) hφ Φ hΦ x y q hxy X (genericLieCoefficientAction G σ X) (hd X) r

end Langlands.Endoscopy.Weighted.Facet.GaloisTransport
