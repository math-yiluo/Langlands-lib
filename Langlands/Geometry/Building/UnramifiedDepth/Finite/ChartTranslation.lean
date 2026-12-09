import Langlands.Geometry.Building.UnramifiedDepth.UpperDepth
import Langlands.Geometry.Building.TameDescent.IntegerBuildingChartRigidity

/-! # Translation of upper chart comparisons -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalField Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Geometry.Building.KPApartmentData.IsChartIso

variable {k K : Type u} [Field k] [Field K]
  {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {T : CommGroupScheme (Spec (CommRingCat.of K))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
  {i : S.toGrp ⟶ G} {j : T.toGrp ⟶ H} [Mono i.hom.hom.left] [Mono j.hom.hom.left]
  {v : kˣ → ℝ} {w : Kˣ → ℝ} {B : KPApartmentData i v} {C : KPApartmentData j w}
  {θ : rationalPoints G →* rationalPoints H} {c : rationalPoints H}
  {a : B.Apartment ≃ᵃ[ℝ] C.Apartment} {E : B.ReducedBuilding ≃ C.ReducedBuilding}

/-- Translating the image of a chart conjugates its point homomorphism. -/
theorem trans_mulAction (hE : IsChartIso B C θ c a E) (p : rationalPoints H) :
    IsChartIso B C ((MulAut.conj p).toMonoidHom.comp θ) (p * c) a
      (E.trans (MulAction.toPerm p)) := by
  refine ⟨fun g x => ?_, hE.transportedRoots_eq⟩
  rw [Equiv.trans_apply, hE.map_smul_apartmentMap, MulAction.toPerm_apply, ← mul_smul]
  congr 1
  simp [mul_assoc]

end Langlands.Geometry.Building.KPApartmentData.IsChartIso

namespace Langlands.Geometry.Building.MaximalUnramified.BuildingData

variable {F l : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l] [Algebra (inertiaFixedField l) (inertiaFixedField F)]
  {G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField l)))} [IsAffineHom G.X.hom]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (B : BuildingData l G) (C : BuildingData F H)

local notation "Kₗ" => inertiaFixedField l
local notation "Kꜰ" => inertiaFixedField F
local notation "Ωₗ" => SeparableClosure l
local notation "Ωꜰ" => SeparableClosure F
local notation "Oₗ" => fixedFieldIntegers l
local notation "Oꜰ" => fixedFieldIntegers F

/-- Translating a matched upper point gives the depth comparison for the
coefficient map followed by the corresponding inner automorphism. -/
theorem map_depth_of_translated_chartIso
    (g : baseChanged Kₗ Kꜰ G ≅ H)
    (hbij : Function.Bijective (algebraMap Kₗ Kꜰ))
    (horder : ∀ t : Kₗˣ, IntegerValuation.order (MaximalUnramified.valuation F)
      (Units.map (algebraMap Kₗ Kꜰ).toMonoidHom t) =
        IntegerValuation.order (MaximalUnramified.valuation l) t)
    (f : Ωₗ ≃+* Ωꜰ)
    (he : (algebraMap Kꜰ Ωꜰ).comp (algebraMap Kₗ Kꜰ) =
      f.toRingHom.comp (algebraMap Kₗ Ωₗ))
    (hval : ∀ z, algebraicExtensionAddValuation F Ωꜰ (f z) =
      algebraicExtensionAddValuation l Ωₗ z)
    (hT : IsTorus B.centralizer.Z) (hU : IsTorus C.centralizer.Z)
    {c : rationalPoints H} {a : B.Apartment ≃ᵃ[ℝ] C.Apartment}
    {E : B.ReducedBuilding ≃ C.ReducedBuilding}
    (hE : B.apartment.IsChartIso C.apartment
      ((rationalPoints.map g.hom).comp (rationalExtend Kₗ Kꜰ G)) c a E)
    (p : rationalPoints H) (x : B.Apartment) (y : C.Apartment)
    (hxy : p • E (B.apartmentMap x) = C.apartmentMap y) (r : ℝ≥0) :
    let g' := g ≪≫ H.innerIso p
    (B.minimalCongruentMoyPrasad hT x r).map
        ((rationalPoints.map g'.hom).comp (rationalExtend Kₗ Kꜰ G)) =
      C.minimalCongruentMoyPrasad hU y r ∧
    ∀ X : GenericLie Oₗ G,
      GenericLie.map Oꜰ g'.hom (GenericLie.baseChangeMap Oₗ Oꜰ Kꜰ G X) ∈
        C.moyPrasadDepthLie hU y r ↔ X ∈ B.moyPrasadDepthLie hT x r := by
  intro g'
  obtain ⟨c', s', a', E', hs', hE', hdepth⟩ :=
    B.exists_chartIso_of_fieldIso_with_depth C g' hbij horder f he hval hT hU
  let θ := (rationalPoints.map g.hom).comp (rationalExtend Kₗ Kꜰ G)
  let θ' := (rationalPoints.map g'.hom).comp (rationalExtend Kₗ Kꜰ G)
  have hθ : (MulAut.conj p).toMonoidHom.comp θ = θ' := by
    apply MonoidHom.ext
    intro z
    change (MulAut.conj p) (rationalPoints.map g.hom (rationalExtend Kₗ Kꜰ G z)) =
      rationalPoints.map (g.hom ≫ (H.innerIso p).hom) (rationalExtend Kₗ Kꜰ G z)
    rw [rationalPoints.map_comp_apply, rationalPoints_map_innerIso]
    rfl
  have hTranslate := hE.trans_mulAction p
  change B.apartment.IsChartIso C.apartment
    ((MulAut.conj p).toMonoidHom.comp θ) (p * c) a (E.trans (MulAction.toPerm p)) at hTranslate
  rw [hθ] at hTranslate
  have hsurj : Function.Surjective θ' := by
    let e := isoPointsEquiv g' (Over.mk (𝟙 (Spec (CommRingCat.of Kꜰ))))
    have hmap : Function.Surjective (rationalPoints.map g'.hom) := e.surjective
    exact hmap.comp (rationalExtend_bijective_of_bijective Kₗ Kꜰ G hbij).surjective
  have hEq : E.trans (MulAction.toPerm p) = E' :=
    IntegerValuationBuildingData.chartIso_eq (B := B) (C := C)
      (MaximalUnramified.exists_order_eq_one l) (MaximalUnramified.exists_order_eq_one F)
      hsurj hTranslate hE'
  have hxy' : E' (B.apartmentMap x) = C.apartmentMap y := by
    rw [← hEq]
    exact hxy
  have hr := hdepth x y hxy' r
  exact ⟨hr, B.map_baseChangeMap_mem_moyPrasadDepthLie_iff
    C g' hbij f he hval hT hU x y r hr⟩

end Langlands.Geometry.Building.MaximalUnramified.BuildingData
