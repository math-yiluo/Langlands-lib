import Langlands.Shimura.PEL.HarrisKottwitzPlaceModelNaturality
import Langlands.Geometry.EtaleCoefficientDiagramPullback

/-! # Geometric coefficient transitions as mixed pullbacks over models -/

noncomputable section

universe u w₁ w₂ wR

open CategoryTheory AlgebraicGeometry
open Langlands.Geometry EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.PEL.HarrisKottwitz

section Comparison

variable {V U M : Scheme.{u}} {R : Type u} [CommRing R]

/-- For `π : V ⟶ U`, `j : U ⟶ M` and `e : j^* 𝓜 ≅ S`, the comparison
`π^* S ≅ (π ≫ j)^* 𝓜`. -/
def geometricModelComparison (π : V ⟶ U) (j : U ⟶ M) {𝓜 : ModuleSheaf M R}
    {S : ModuleSheaf U R} (e : (inverseImage j R).obj 𝓜 ≅ S) :
    (inverseImage π R).obj S ≅ (inverseImage (π ≫ j) R).obj 𝓜 :=
  ((inverseImage π R).mapIso e).symm ≪≫
    (projectionInverseImageIso R j (π ≫ j) π rfl).app 𝓜

theorem geometricModelComparison_hom (π : V ⟶ U) (j : U ⟶ M) {𝓜 : ModuleSheaf M R}
    {S : ModuleSheaf U R} (e : (inverseImage j R).obj 𝓜 ≅ S) :
    (geometricModelComparison π j e).hom =
      (inverseImage π R).map e.inv ≫ (projectionInverseImageIso R j (π ≫ j) π rfl).hom.app 𝓜 :=
  rfl

end Comparison

section Transition

variable {MX MY UX UY VX VY : Scheme.{u}} {R : Type u} [CommRing R]
  {Φ : MX ⟶ MY} {T : UX ⟶ UY} {jX : UX ⟶ MX} {jY : UY ⟶ MY} (hA : jX ≫ Φ = T ≫ jY)
  {Tbar : VX ⟶ VY} {πX : VX ⟶ UX} {πY : VY ⟶ UY} (hT : πX ≫ T = Tbar ≫ πY)

include hA hT in
/-- The geometric map lies over the morphism of models. -/
theorem geometricModel_comm : Tbar ≫ πY ≫ jY = (πX ≫ jX) ≫ Φ := by
  have h := congrArg (· ≫ jY) hT
  simp only [Category.assoc] at h ⊢
  rw [hA, h]

include hA in
/-- The canonical comparison of the two inverse images along the square of generic
fibres, read through the model, is the square comparison. -/
theorem squareInverseImageMap_eq_model (hg : Tbar ≫ πY ≫ jY = (πX ≫ jX) ≫ Φ)
    (𝓜Y : ModuleSheaf MY R) :
    (inverseImage Tbar R).map ((projectionInverseImageIso R jY (πY ≫ jY) πY rfl).hom.app 𝓜Y) ≫
      (projectionInverseImageIso R (πY ≫ jY) ((πX ≫ jX) ≫ Φ) Tbar hg).hom.app 𝓜Y ≫
      (projectionInverseImageIso R Φ ((πX ≫ jX) ≫ Φ) (πX ≫ jX) rfl).inv.app 𝓜Y ≫
      (projectionInverseImageIso R jX (πX ≫ jX) πX rfl).inv.app ((inverseImage Φ R).obj 𝓜Y) ≫
      (inverseImage πX R).map ((projectionInverseImageIso R Φ (T ≫ jY) jX hA).hom.app 𝓜Y) ≫
      (inverseImage πX R).map ((projectionInverseImageIso R jY (T ≫ jY) T rfl).inv.app 𝓜Y) =
    squareInverseImageMap R πY πX T Tbar hT ((inverseImage jY R).obj 𝓜Y) := by
  have h1 : πX ≫ T ≫ jY = (πX ≫ jX) ≫ Φ := by rw [Category.assoc, hA]
  have h2 : (Tbar ≫ πY) ≫ jY = (πX ≫ jX) ≫ Φ := by rw [Category.assoc, hg]
  have h3 : (πX ≫ T) ≫ jY = (πX ≫ jX) ≫ Φ := by rw [Category.assoc, h1]
  let κ := (inverseImage πX R).mapIso ((projectionInverseImageIso R jY (T ≫ jY) T rfl).app 𝓜Y) ≪≫
      (projectionInverseImageIso R (T ≫ jY) ((πX ≫ jX) ≫ Φ) πX h1).app 𝓜Y
  rw [← Iso.cancel_iso_hom_right _ _ κ]
  have pA := projectionInverseImageIso_paste R Φ (T ≫ jY) ((πX ≫ jX) ≫ Φ) jX πX (πX ≫ jX)
    hA h1 rfl rfl 𝓜Y
  have pB := projectionInverseImageIso_paste R jY (πY ≫ jY) ((πX ≫ jX) ≫ Φ) πY Tbar
    (Tbar ≫ πY) rfl hg h2 rfl 𝓜Y
  have pC := projectionInverseImageIso_paste R jY (T ≫ jY) ((πX ≫ jX) ≫ Φ) T πX (πX ≫ T)
    rfl h1 h3 rfl 𝓜Y
  have cC := projectionInverseImageIso_congr_comp R T πX hT hT.symm ((inverseImage jY R).obj 𝓜Y)
  have cT := projectionInverseImageIso_congr_top R jY hT.symm h2 h3 𝓜Y
  have hBB : (inverseImage πX R).map
        ((projectionInverseImageIso R jY (T ≫ jY) T rfl).inv.app 𝓜Y) ≫
      (inverseImage πX R).map
        ((projectionInverseImageIso R jY (T ≫ jY) T rfl).hom.app 𝓜Y) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  simp only [κ, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
  rw [reassoc_of% hBB, pA, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app,
    Category.comp_id, pB]
  dsimp only [squareInverseImageMap]
  rw [pC]
  simp only [Category.assoc]
  rw [← cC]
  simp only [Category.assoc]
  rw [Iso.inv_hom_id_app_assoc, cT]

variable {𝓜X : ModuleSheaf MX R} {𝓜Y : ModuleSheaf MY R}
  {SX : ModuleSheaf UX R} {SY : ModuleSheaf UY R}
  (eX : (inverseImage jX R).obj 𝓜X ≅ SX) (eY : (inverseImage jY R).obj 𝓜Y ≅ SY)
  (τ : (inverseImage T R).obj SY ⟶ SX) (a : (inverseImage Φ R).obj 𝓜Y ⟶ 𝓜X)

/-- Let `a : Φ^* 𝓜Y ⟶ 𝓜X` be a map of model sheaves whose restriction along `jX` is the
transition `τ : T^* SY ⟶ SX` read through `eX`, `eY` and the square `jX ≫ Φ = T ≫ jY`.
Then the geometric transition `T̄^* πY^* SY ⟶ πX^* SX`, i.e. the square comparison
followed by `πX^* τ`, agrees with the coefficient map of the mixed pullback along `T̄`
under the comparisons `πX^* SX ≅ (πX ≫ jX)^* 𝓜X` and `πY^* SY ≅ (πY ≫ jY)^* 𝓜Y`. -/
theorem geometricModelTransition_coefficients
    (ha : (inverseImage jX R).map a =
      (projectionInverseImageIso R Φ (T ≫ jY) jX hA).hom.app 𝓜Y ≫
        (projectionInverseImageIso R jY (T ≫ jY) T rfl).inv.app 𝓜Y ≫
          (inverseImage T R).map eY.hom ≫ τ ≫ eX.inv) :
    squareInverseImageMap R πY πX T Tbar hT SY ≫ (inverseImage πX R).map τ ≫
        (geometricModelComparison πX jX eX).hom =
      (inverseImage Tbar R).map (geometricModelComparison πY jY eY).hom ≫
        (projectionInverseImageIso R (πY ≫ jY) ((πX ≫ jX) ≫ Φ) Tbar
          (geometricModel_comm hA hT)).hom.app 𝓜Y ≫
          modelCoefficientChange a (πX ≫ jX) := by
  have hqa : (inverseImage (πX ≫ jX) R).map a =
      (projectionInverseImageIso R jX (πX ≫ jX) πX rfl).inv.app ((inverseImage Φ R).obj 𝓜Y) ≫
        (inverseImage πX R).map ((inverseImage jX R).map a) ≫
          (projectionInverseImageIso R jX (πX ≫ jX) πX rfl).hom.app 𝓜X := by
    have hn := (projectionInverseImageIso R jX (πX ≫ jX) πX rfl).hom.naturality a
    dsimp only [Functor.comp_map] at hn
    rw [hn, Iso.inv_hom_id_app_assoc]
  have hnat := squareInverseImageMap_naturality R πY πX T Tbar hT eY.inv
  have hcoh := squareInverseImageMap_eq_model hA hT (geometricModel_comm hA hT) 𝓜Y
  have hEE : (inverseImage πX R).map ((inverseImage T R).map eY.inv) ≫
      (inverseImage πX R).map ((inverseImage T R).map eY.hom) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  simp only [geometricModelComparison_hom, modelCoefficientChange, hqa, ha,
    CategoryTheory.Functor.map_comp, Category.assoc]
  rw [reassoc_of% hcoh, reassoc_of% hnat, reassoc_of% hEE]

variable [HasDerivedCategory.{w₁} (ModuleSheaf VX R)] [HasDerivedCategory.{w₂} (ModuleSheaf VY R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]

/-- Cohomology pullback along `T̄` with the geometric transition is the mixed pullback
along `T̄` over the morphism of models `Φ` with coefficient map `a`, under the comparisons
of `πX^* SX` and `πY^* SY` with inverse images of the model sheaves. -/
theorem geometricModelTransition_cohomology
    (ha : (inverseImage jX R).map a =
      (projectionInverseImageIso R Φ (T ≫ jY) jX hA).hom.app 𝓜Y ≫
        (projectionInverseImageIso R jY (T ≫ jY) T rfl).inv.app 𝓜Y ≫
          (inverseImage T R).map eY.hom ≫ τ ≫ eX.inv) (n : ℕ) :
    cohomologyPullbackWithCoefficients Tbar R n
        (squareInverseImageMap R πY πX T Tbar hT SY ≫ (inverseImage πX R).map τ) ≫
        (cohomology VX R n).map (geometricModelComparison πX jX eX).hom =
      (cohomology VY R n).map (geometricModelComparison πY jY eY).hom ≫
        modelMixedPullback a n Tbar (geometricModel_comm hA hT) := by
  have hc := geometricModelTransition_coefficients hA hT eX eY τ a ha
  simp only [modelMixedPullback, modelCohomologyPullback, cohomologyPullbackWithCoefficients,
    Category.assoc]
  rw [cohomologyPullback_naturality_assoc]
  congr 1
  simp only [← CategoryTheory.Functor.map_comp]
  congr 1

end Transition

end Langlands.Shimura.PEL.HarrisKottwitz
