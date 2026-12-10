import Langlands.Geometry.EtaleFrobeniusCoefficientScalars
import Langlands.Geometry.EtaleProductRingProjection

/-! # Projection of the Frobenius on the sections at a fixed point -/

noncomputable section

universe u

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Functor Opposite
open EtaleCohomologyAction EtaleDerivedSections EtaleInverseImage EtaleProductRingProjection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1300000

variable {k : Type u} [Field k] [Finite k]
variable {X₀ X C Y : Scheme.{u}} (f₀ : X₀ ⟶ Spec (.of k)) (pr : X ⟶ X₀)
variable (Fj : X ⟶ X) (j : ℕ)
variable (hFj : Fj ≫ pr = pr ≫ End.asHom (End.of f₀.modelFrobenius ^ j))
variable (c : C ⟶ X) (y : Y ⟶ C) (hy : y ≫ c = (y ≫ c) ≫ Fj)

/-- Inverse image of the coefficients along the successive maps from a fixed point. -/
abbrev pointCoefficient (R : Type u) [CommRing R] (pr : X ⟶ X₀) (c : C ⟶ X) (y : Y ⟶ C) :
    ModuleSheaf X₀ R ⥤ ModuleSheaf Y R :=
  inverseImage pr R ⋙ inverseImage c R ⋙ inverseImage y R

/-- The sheaf map at a point fixed by a lift of Frobenius, using the same
inverse-image square as the identity correspondence in the local operator. -/
def pointFrobenius (R : Type u) [CommRing R] :
    pointCoefficient R pr c y ⟶ pointCoefficient R pr c y :=
  whiskerLeft (inverseImage pr R) (inverseImageSquare R c Fj y (y ≫ c) hy).hom ≫
    (Functor.associator _ _ _).inv ≫
    whiskerRight (frobeniusCoefficient (𝒪 := R) f₀ pr Fj j hFj) (inverseImage (y ≫ c) R) ≫
    whiskerLeft (inverseImage pr R) (inverseImageComp R c y).inv

/-- For identical legs and the identity coefficient morphism, the local
operator is obtained by taking sections of the point Frobenius map. -/
theorem localOperator_eq_pointFrobenius
    (R : Type u) [CommRing R] {Ω : Type u} [Field Ω] (z : Spec (.of Ω) ⟶ C)
    (hz : z ≫ c = (z ≫ c) ≫ Fj) (L : ℕᵒᵖ ⥤ ModuleSheaf X₀ R) :
    localOperator
      ((Functor.associator L (inverseImage pr R) (inverseImage Fj R)).hom ≫
        whiskerLeft L (frobeniusCoefficient (𝒪 := R) f₀ pr Fj j hFj))
      (𝟙 ((L ⋙ inverseImage pr R) ⋙ inverseImage c R)) z hz =
      whiskerLeft L (whiskerRight (pointFrobenius f₀ pr Fj j hFj c z hz R)
        (sections (Spec (.of Ω)) R)) := by
  apply NatTrans.ext
  funext r
  simp only [localOperator, pointFrobenius, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    NatTrans.id_app, associator_hom_app, associator_inv_app, Category.id_comp,
    (inverseImage z R).map_id]
  let B := (inverseImage pr R).obj (L.obj r)
  let a := (inverseImageSquare R c Fj z (z ≫ c) hz).hom.app B
  let b := (inverseImage (z ≫ c) R).map
    ((frobeniusCoefficient (𝒪 := R) f₀ pr Fj j hFj).app (L.obj r))
  let d := (inverseImageComp R c z).inv.app B
  exact congrArg (fun t => (sections (Spec (.of Ω)) R).map (a ≫ b ≫ t)) (Category.comp_id d)

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)

set_option hygiene false in
local notation "E[" Z "]" => sheafExtendScalars φ Z
set_option hygiene false in
local notation "I[" f "]" => inverseImage f R
set_option hygiene false in
local notation "J[" f "]" => inverseImage f S
set_option hygiene false in
local notation "e[" f "]" => inverseImageExtendScalarsIso φ f

/-- Scalar extension can be applied before or after taking the inverse images
that define the point coefficient sheaf. -/
def pointCoefficientExtendScalarsIso :
    E[X₀] ⋙ pointCoefficient S pr c y ≅ pointCoefficient R pr c y ⋙ E[Y] :=
  (Functor.associator E[X₀] J[pr] (J[c] ⋙ J[y])).symm ≪≫
    isoWhiskerRight e[pr] (J[c] ⋙ J[y]) ≪≫
    Functor.associator I[pr] E[X] (J[c] ⋙ J[y]) ≪≫
    isoWhiskerLeft I[pr] ((Functor.associator E[X] J[c] J[y]).symm ≪≫
      isoWhiskerRight e[c] J[y] ≪≫ Functor.associator I[c] E[C] J[y] ≪≫
      isoWhiskerLeft I[c] e[y]) ≪≫
    (Functor.associator I[pr] (I[c] ⋙ I[y]) E[Y]).symm

@[reassoc]
theorem pointFrobenius_extendScalars (G : ModuleSheaf X₀ R) :
    (pointCoefficientExtendScalarsIso pr c y φ).hom.app G ≫
        E[Y].map ((pointFrobenius f₀ pr Fj j hFj c y hy R).app G) =
      (pointFrobenius f₀ pr Fj j hFj c y hy S).app (E[X₀].obj G) ≫
        (pointCoefficientExtendScalarsIso pr c y φ).hom.app G := by
  let B := I[pr].obj G
  let d := e[pr].hom.app G
  let α := (frobeniusCoefficient (𝒪 := R) f₀ pr Fj j hFj).app G
  let β := (frobeniusCoefficient (𝒪 := S) f₀ pr Fj j hFj).app (E[X₀].obj G)
  let q := y ≫ c
  let s := (inverseImageSquare S c Fj y q hy).hom
  let a := (inverseImageComp R c y)
  let b := (inverseImageComp S c y)
  have hs := s.naturality d
  have he := e[q].hom.naturality α
  have hb := b.inv.naturality d
  simp only [Functor.comp_map] at hs he hb
  have hcomp :
      e[q].hom.app B ≫ E[Y].map (a.inv.app B) =
        b.inv.app (E[X].obj B) ≫ J[y].map (e[c].hom.app B) ≫ e[y].hom.app (I[c].obj B) := by
    have h : J[y].map (e[c].hom.app B) ≫ e[y].hom.app (I[c].obj B) ≫ E[Y].map (a.hom.app B) =
        b.hom.app (E[X].obj B) ≫ e[q].hom.app B := by
      simpa only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, associator_hom_app,
        associator_inv_app, Category.id_comp] using
        congrArg (fun t => t.app B) (inverseImageExtendScalarsIso_comp φ c y)
    apply (cancel_mono (E[Y].map (a.hom.app B))).mp
    simp only [Category.assoc, h, Iso.inv_hom_id_app_assoc, ← (E[Y]).map_comp,
      Iso.inv_hom_id_app]
    rw [(E[Y]).map_id]
    exact Category.comp_id (e[q].hom.app B)
  simp only [pointCoefficientExtendScalarsIso, pointFrobenius, Iso.trans_hom, Iso.symm_hom,
    isoWhiskerLeft_hom, isoWhiskerRight_hom, NatTrans.comp_app, whiskerLeft_app,
    whiskerRight_app, associator_hom_app, associator_inv_app, Functor.comp_map,
    Category.id_comp, Functor.map_comp, Category.assoc]
  change J[y].map (J[c].map d) ≫ J[y].map (e[c].hom.app B) ≫ e[y].hom.app (I[c].obj B) ≫
      E[Y].map ((inverseImageSquare R c Fj y q hy).hom.app B) ≫ E[Y].map (I[q].map α) ≫
      E[Y].map (a.inv.app B) =
    s.app (J[pr].obj (E[X₀].obj G)) ≫ J[q].map β ≫ b.inv.app (J[pr].obj (E[X₀].obj G)) ≫
      J[y].map (J[c].map d) ≫ J[y].map (e[c].hom.app B) ≫ e[y].hom.app (I[c].obj B)
  rw [inverseImageExtendScalarsIso_square_assoc, reassoc_of% hs, ← reassoc_of% he]
  have hφ : J[q].map (J[Fj].map d) ≫ J[q].map (e[Fj].hom.app B) ≫ J[q].map (E[X].map α) =
      J[q].map β ≫ J[q].map d := by
    rw [← (J[q]).map_comp, ← (J[q]).map_comp, frobeniusCoefficient_extendScalars, (J[q]).map_comp]
  rw [reassoc_of% hφ, hcomp, reassoc_of% hb]

variable {ι : Type u} [DecidableEq ι] (A : ι → Type u) [∀ i, CommRing (A i)] (l : ι)

set_option hygiene false in
local notation "ev" => Pi.evalRingHom A l
set_option hygiene false in
local notation "Ext" => ModuleCat.extendScalars ev

/-- Sections of the point coefficient sheaf commute with projection to a
factor of a product of coefficient rings. -/
def pointSectionsFactorProjectionIso :
    (sheafExtendScalars ev X₀ ⋙ pointCoefficient (A l) pr c y) ⋙ sections Y (A l) ≅
      (pointCoefficient (∀ i, A i) pr c y ⋙ sections Y (∀ i, A i)) ⋙ Ext :=
  isoWhiskerRight (pointCoefficientExtendScalarsIso pr c y ev) (sections Y (A l)) ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft (pointCoefficient (∀ i, A i) pr c y) (sectionsFactorProjectionIso A l Y).symm ≪≫
    (Functor.associator _ _ _).symm

/-- The section comparison intertwines the Frobenius at a fixed point. -/
theorem pointSectionsFactorProjectionIso_frobenius (G : ModuleSheaf X₀ (∀ i, A i)) :
    let ξ := pointSectionsFactorProjectionIso pr c y A l
    let T := (pointFrobenius f₀ pr Fj j hFj c y hy (∀ i, A i)).app G
    let T' := (pointFrobenius f₀ pr Fj j hFj c y hy (A l)).app ((sheafExtendScalars ev X₀).obj G)
    (sections Y (A l)).map T' ≫ ξ.hom.app G =
      ξ.hom.app G ≫ (Ext).map ((sections Y (∀ i, A i)).map T) := by
  dsimp only
  let e := (pointCoefficientExtendScalarsIso pr c y ev).hom.app G
  let ξ := (sectionsFactorProjectionIso A l Y).inv
  let T := (pointFrobenius f₀ pr Fj j hFj c y hy (∀ i, A i)).app G
  let T' := (pointFrobenius f₀ pr Fj j hFj c y hy (A l)).app ((sheafExtendScalars ev X₀).obj G)
  have h := ξ.naturality T
  simp only [Functor.comp_map] at h
  simp only [pointSectionsFactorProjectionIso, Iso.trans_hom, Iso.symm_hom, isoWhiskerRight_hom,
    isoWhiskerLeft_hom, NatTrans.comp_app, whiskerRight_app, whiskerLeft_app,
    associator_hom_app, associator_inv_app, Category.id_comp, Category.comp_id, Category.assoc]
  change (sections Y (A l)).map T' ≫ (sections Y (A l)).map e ≫ ξ.app _ =
    (sections Y (A l)).map e ≫ ξ.app _ ≫ (Ext).map ((sections Y (∀ i, A i)).map T)
  rw [← h, ← (sections Y (A l)).map_comp_assoc, ← (sections Y (A l)).map_comp_assoc,
    pointFrobenius_extendScalars]

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
