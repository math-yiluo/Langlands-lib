import Langlands.Geometry.Building.GaloisAffineRootAction
import Langlands.Geometry.Building.KPRootGroupLiftIndependence
import Langlands.Geometry.Building.KPUnramifiedLiftParahoricDescent
import Langlands.Geometry.Building.UnramifiedGaloisFixedBuildingPointProof
import Langlands.Geometry.Building.ValuationBuildingChartIso

/-! # The fixed building in an apartment lift -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj

namespace Langlands.Geometry.Building.ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G} {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift)

local notation "K" => inertiaFixedField F

private abbrev apartmentPointAction {k : Type u} [Field k]
    {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
    {i : S.toGrp ⟶ H} [Mono i.hom.hom.left] {ω : kˣ → ℝ}
    (D : KPApartmentData i ω) : SMul (rationalPoints H) D.ReducedBuilding :=
  inferInstance

set_option backward.isDefEq.respectTransparency true in
/-- The lift used to calculate the depth groups realizes the entire fixed
building for the coefficient action in its own upstairs apartment. -/
theorem range_buildingMap_eq_galoisFixed (y₀ : P.Apartment) :
    Set.range L.buildingMap =
      {y | ∀ σ : K ≃ₐ[F] K,
        KPApartmentData.galoisQuotientAction F K t.iT L.apartment (L.galoisStable y₀) σ y = y} := by
  let : Mono t.upstairsInclusion.hom.hom.left := mono_of_isMaximalSplitTorus t.isMaximalSplitTorus
  let : Mono ((GroupScheme.baseChange (algebraBaseMap F K)).map t.iT).hom.hom.left :=
    mono_of_isMaximalSplitTorus t.isMaximalSplitTorus
  let action : SMul (rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
      L.apartment.ReducedBuilding := apartmentPointAction L.apartment
  apply Set.ext
  intro y
  constructor
  · rintro ⟨z, rfl⟩ σ
    obtain ⟨g, w, rfl⟩ := P.toValuationBuildingData.exists_smul_apartmentMap z
    let gK : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G) :=
      rationalExtend F K G g
    change KPApartmentData.galoisQuotientAction F K t.iT L.apartment (L.galoisStable y₀) σ
      (L.buildingMap (g • P.apartmentMap w)) = L.buildingMap (g • P.apartmentMap w)
    rw [L.buildingMap_smul, L.buildingMap_apartmentMap]
    change KPApartmentData.galoisQuotientAction F K t.iT L.apartment (L.galoisStable y₀) σ
        (gK • L.apartment.apartmentMap (L.e w)) = gK • L.apartment.apartmentMap (L.e w)
    have hgK : rationalConjugate F K G σ gK = gK := rationalConjugate_rationalExtend F K G σ g
    have hSmul := KPApartmentData.galoisQuotientAction_smul F K t.iT L.apartment
      (L.galoisStable y₀) σ gK (L.apartment.apartmentMap (L.e w))
    exact hSmul.trans (congrArg₂ (· • ·) hgK (L.apartmentMap_e_galoisFixed w σ))
  · intro hy
    change ∀ σ : K ≃ₐ[F] K, KPApartmentData.galoisQuotientAction F K t.iT L.apartment
      (L.galoisStable y₀) σ y = y at hy
    have h := unramifiedGaloisFixedBuildingPoint
    unfold UnramifiedGaloisFixedBuildingPointStatement at h
    set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances
        obtain ⟨g, x, hx, hgx⟩ := h F G P.isConnectedReductive P.S P.i P.isMaximalSplitTorus
          t.T t.iT t.f t.factor t.isMaximalSplitTorus L.apartment L.centralizer
          L.isOmegaCompatible (L.galoisStable y₀) y hy
    obtain ⟨w, hw⟩ := L.exists_eq_e_of_fixed x hx
    let gK : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G) :=
      rationalExtend F K G g
    refine ⟨g • P.apartmentMap w, ?_⟩
    rw [L.buildingMap_smul, L.buildingMap_apartmentMap]
    exact (congrArg (fun z => gK • L.apartment.apartmentMap z) hw).symm.trans hgx

/-- Coefficient conjugation on the lift has its affine chart with translating point one. -/
theorem isChartIso_galoisQuotientAction (y₀ : P.Apartment) (σ : K ≃ₐ[F] K) :
    L.apartment.IsChartIso L.apartment (rationalConjugate F K G σ).toMonoidHom 1
      (KPApartmentData.galoisAffineAction F K t.iT L.apartment (L.galoisStable y₀) σ)
      (KPApartmentData.galoisQuotientAction F K t.iT L.apartment (L.galoisStable y₀) σ) := by
  have hr := KPApartmentData.transportedRoots_galoisAffineAction F K t.iT L.apartment
    (L.galoisStable y₀) σ
  refine ⟨fun g x => ?_, hr⟩
  exact (KPApartmentData.galoisQuotientAction_smul F K t.iT L.apartment
    (L.galoisStable y₀) σ g (L.apartment.apartmentMap x)).trans (by
      rw [KPApartmentData.galoisQuotientAction_apartmentMap, mul_one]
      rfl)

end Langlands.Geometry.Building.ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift
