import Langlands.Geometry.EtaleInverseImageScalarCoherence
import Langlands.Geometry.EtaleInverseImageSquareLaws
import Langlands.Geometry.EtaleProductRingProjectionCoherence

/-! # Scalar extension and the coefficient maps of a commuting square -/

noncomputable section

namespace Langlands.Geometry.EtaleInverseImage

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Functor Opposite
open EtaleCohomologyAction EtaleDerivedSections

universe u

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
variable {X Y X' Y' : Scheme.{u}}

local notation "E[" Z "]" => sheafExtendScalars φ Z
local notation "I[" f "]" => inverseImage f R
local notation "J[" f "]" => inverseImage f S
local notation "e[" f "]" => inverseImageExtendScalarsIso φ f

@[reassoc]
private theorem inverseImageExtendScalarsIso_comp_app
    (f : Y ⟶ X) (j : Y' ⟶ Y) (F : ModuleSheaf X R) :
    J[j].map (e[f].hom.app F) ≫ e[j].hom.app (I[f].obj F) ≫
        E[Y'].map ((inverseImageComp R f j).hom.app F) =
      (inverseImageComp S f j).hom.app (E[X].obj F) ≫ e[j ≫ f].hom.app F := by
  have h := congrArg (fun t => t.app F) (inverseImageExtendScalarsIso_comp φ f j)
  simpa only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, associator_hom_app,
    associator_inv_app, Category.id_comp] using h

@[reassoc]
private theorem inverseImageExtendScalarsIso_congr_app
    {f i : Y' ⟶ X} (h : f = i) (F : ModuleSheaf X R) :
    e[f].hom.app F ≫ E[Y'].map ((inverseImageCongr R h).hom.app F) =
      (inverseImageCongr S h).hom.app (E[X].obj F) ≫ e[i].hom.app F := by
  subst h
  simp only [inverseImageCongr_refl, Iso.refl_hom, NatTrans.id_app, E[Y'].map_id]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Inverse-image comparisons for commuting squares commute with scalar extension. -/
@[reassoc]
theorem inverseImageExtendScalarsIso_square
    (f : Y ⟶ X) (i : X' ⟶ X) (j : Y' ⟶ Y) (g : Y' ⟶ X')
    (h : j ≫ f = g ≫ i) (F : ModuleSheaf X R) :
    J[j].map (e[f].hom.app F) ≫ e[j].hom.app (I[f].obj F) ≫
        E[Y'].map ((inverseImageSquare R f i j g h).hom.app F) =
      (inverseImageSquare S f i j g h).hom.app (E[X].obj F) ≫
        J[g].map (e[i].hom.app F) ≫ e[g].hom.app (I[i].obj F) := by
  let c := E[Y'].mapIso ((inverseImageComp R i g).app F)
  apply (Iso.cancel_iso_hom_right _ _ c).mp
  simp only [c, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
  have hR : (inverseImageSquare R f i j g h).hom.app F ≫ (inverseImageComp R i g).hom.app F =
      (inverseImageComp R f j).hom.app F ≫ (inverseImageCongr R h).hom.app F := by
    simp only [inverseImageSquare, projectionInverseImageIso, Iso.trans_hom, Iso.symm_hom,
      NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [← E[Y'].map_comp, hR, E[Y'].map_comp,
    inverseImageExtendScalarsIso_comp_app_assoc, inverseImageExtendScalarsIso_congr_app,
    inverseImageExtendScalarsIso_comp_app]
  simp only [inverseImageSquare, projectionInverseImageIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app_assoc]

end Langlands.Geometry.EtaleInverseImage

namespace Langlands.Geometry.EtaleProductRingProjection

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Functor Opposite
open EtaleCohomologyAction EtaleDerivedSections EtaleInverseImage EtaleTorsorTrace
open Langlands.Shimura.Coefficients

universe u

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {ι : Type u} (R : ι → Type u) [∀ i, CommRing (R i)] (j : ι)
variable {X C : Scheme.{u}} (c₁ c₂ : C ⟶ X)
variable {L : ℕᵒᵖ ⥤ ModuleSheaf X (∀ i, R i)}

local notation "A" => (∀ i, R i)
local notation "B" => R j
local notation "ev" => Pi.evalRingHom R j
local notation "E[" Z "]" => sheafExtendScalars ev Z

/-- Projection to a coefficient factor of the map between the pullbacks
along the two legs of a correspondence. -/
def projectedCorrespondenceCoefficient (v : L ⋙ inverseImage c₂ A ⟶ L ⋙ inverseImage c₁ A) :
    (L ⋙ E[X]) ⋙ inverseImage c₂ B ⟶ (L ⋙ E[X]) ⋙ inverseImage c₁ B :=
  projectedPullbackCoefficient R j c₂ v ≫ (Functor.associator L (inverseImage c₁ A) E[C]).hom ≫
    Functor.whiskerLeft L (inverseImageExtendScalarsIso ev c₁).inv ≫
    (Functor.associator L E[X] (inverseImage c₁ B)).inv

@[simp]
theorem projectedCorrespondenceCoefficient_app (v : L ⋙ inverseImage c₂ A ⟶ L ⋙ inverseImage c₁ A)
    (i : ℕᵒᵖ) :
    (projectedCorrespondenceCoefficient R j c₁ c₂ v).app i =
      (inverseImageExtendScalarsIso ev c₂).hom.app (L.obj i) ≫ E[C].map (v.app i) ≫
        (inverseImageExtendScalarsIso ev c₁).inv.app (L.obj i) := by
  simp only [projectedCorrespondenceCoefficient, NatTrans.comp_app, projectedPullbackCoefficient_app,
    associator_hom_app, associator_inv_app, Functor.whiskerLeft_app]
  simp only [Category.id_comp, Category.comp_id, Category.assoc]

end Langlands.Geometry.EtaleProductRingProjection
