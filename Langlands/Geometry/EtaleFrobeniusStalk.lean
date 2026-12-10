import Langlands.Geometry.EtaleFrobeniusLocalIntertwiner

/-! # Local Frobenius for the identity correspondence -/

noncomputable section

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleInverseImage

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {R : Type u} [CommRing R]

local notation "I[" f "]" => inverseImage f R

section IdentityBaseChange

variable {X X' : Scheme.{u}} {p : X' ⟶ X}
variable {F : X ⟶ X} {F' : X' ⟶ X'}
variable {S : ℕᵒᵖ ⥤ ModuleSheaf X R}
variable {Ω Ω' : Type u} [Field Ω] [Field Ω']
variable {z : Spec (.of Ω) ⟶ X} {z' : Spec (.of Ω') ⟶ X'}

private theorem correspondenceCoefficient_id
    (h : (𝟙 X') ≫ p = p ≫ 𝟙 X) :
    correspondenceCoefficient (L := S) h h (𝟙 _) = 𝟙 _ := by
  let e := isoWhiskerLeft S (inverseImageSquare R p (𝟙 X) (𝟙 X') p h)
  change e.hom ≫ whiskerRight (NatTrans.id (S ⋙ I[𝟙 X])) I[p] ≫ e.inv = 𝟙 _
  rw [whiskerRight_id]
  change e.hom ≫ 𝟙 _ ≫ e.inv = 𝟙 _
  simp only [Category.id_comp, Iso.hom_inv_id]

/-- Base change for the local Frobenius operator of the identity correspondence. -/
theorem identityLocalOperator_baseChange (e : Spec (.of Ω') ≅ Spec (.of Ω))
    (hf : F' ≫ p = p ≫ F) (hz : z' ≫ p = e.hom ≫ z)
    (h : z ≫ 𝟙 X = (z ≫ 𝟙 X) ≫ F) (h' : z' ≫ 𝟙 X' = (z' ≫ 𝟙 X') ≫ F')
    (hp : (𝟙 X') ≫ p = p ≫ 𝟙 X) (φ : S ⋙ I[F] ⟶ S) :
    localOperator (frobeniusCoefficientPullback hf φ) (𝟙 _) z' h' ≫
        (localOperatorBaseChangeIso (S := S) e hp hz).hom =
      (localOperatorBaseChangeIso (S := S) e hp hz).hom ≫ localOperator φ (𝟙 _) z h := by
  simpa only [correspondenceCoefficient_id] using
    localOperator_baseChange e hp hp hf hz h h' φ (𝟙 _)

end IdentityBaseChange

section Stalk

variable {X : Scheme.{u}} {F : X ⟶ X}
variable {S : ℕᵒᵖ ⥤ ModuleSheaf X R}
variable {Ω : Type u} [Field Ω]

local notation "Z" => Spec (CommRingCat.of Ω)
local notation "Q" => sections (Spec (CommRingCat.of Ω)) R

/-- Removing the inverse image along the identity leg identifies the diagram
of sections at an identity correspondence with the diagram at its point. -/
def identityLocalSectionsIso (S : ℕᵒᵖ ⥤ ModuleSheaf X R) (z : Z ⟶ X) :
    ((S ⋙ I[𝟙 X]) ⋙ I[z]) ⋙ Q ≅ (S ⋙ I[z]) ⋙ Q :=
  isoWhiskerRight (Functor.associator _ _ _ ≪≫
    isoWhiskerLeft S (inverseImageComp R (𝟙 X) z ≪≫
      inverseImageCongr R (Category.comp_id z))) Q

/-- At a fixed point, transport from the point to its composite with Frobenius,
then apply the pullback of the Frobenius coefficient map. -/
def pointFrobeniusOperator (φ : S ⋙ I[F] ⟶ S) (z : Z ⟶ X) (hz : z = z ≫ F) :
    (S ⋙ I[z]) ⋙ Q ⟶ (S ⋙ I[z]) ⋙ Q :=
  whiskerRight (whiskerLeft S
    (inverseImageCongr R hz ≪≫ (inverseImageComp R F z).symm).hom ≫
      whiskerRight φ I[z]) Q

/-- The pointwise operator is the local operator of the identity correspondence,
after removing the inverse image along its identity leg. -/
theorem localOperator_identity_eq_pointFrobeniusOperator
    (φ : S ⋙ I[F] ⟶ S) (z : Z ⟶ X) (hz : z = z ≫ F)
    (h : z ≫ 𝟙 X = (z ≫ 𝟙 X) ≫ F) :
    localOperator φ (𝟙 _) z h ≫ (identityLocalSectionsIso S z).hom =
      (identityLocalSectionsIso S z).hom ≫ pointFrobeniusOperator φ z hz := by
  refine NatTrans.ext (funext fun n => ?_)
  let G := S.obj n
  let sec := Q
  let c : z ≫ 𝟙 X = z := Category.comp_id z
  let d := congrArg (fun t => t ≫ F) c
  have hc := (inverseImageCongr R c).hom.naturality (φ.app n)
  have hd : (inverseImageComp R F (z ≫ 𝟙 X)).inv.app G ≫
      (inverseImageCongr R c).hom.app (I[F].obj G) =
    (inverseImageCongr R d).hom.app G ≫ (inverseImageComp R F z).inv.app G := by
    apply (cancel_mono ((inverseImageComp R F z).hom.app G)).mp
    simp only [Category.assoc, inverseImageComp_congr_right_app, Iso.inv_hom_id_app_assoc,
      Iso.inv_hom_id_app, Category.comp_id]
  simp only [localOperator, identityLocalSectionsIso, pointFrobeniusOperator,
    NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, isoWhiskerRight_hom, isoWhiskerLeft_hom,
    Iso.trans_hom, Iso.symm_hom, associator_hom_app, NatTrans.id_app, map_id, Category.id_comp]
  simp only [← Functor.map_comp]
  apply congrArg sec.map
  simp only [inverseImageSquare, projectionInverseImageIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.comp_obj, Category.assoc, Category.id_comp,
    Iso.inv_hom_id_app_assoc]
  dsimp only [Functor.comp_obj, Functor.comp_map] at hc
  rw [hc, reassoc_of% hd]
  rw [reassoc_of% (inverseImageCongr_trans_app R h d G),
    reassoc_of% (inverseImageCongr_trans_app R c hz G)]

end Stalk

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
