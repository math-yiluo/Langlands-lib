import Langlands.Shimura.Coefficients.SiteInverseImageAssociatedUnit
import Langlands.Shimura.Coefficients.SiteDirectImageConstant

/-! # The constant unit in a commutative square of sites -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.Coefficients.SiteInverseImage

variable {C C' D D' : Type (u + 1)}
  [Category.{u} C] [Category.{u} C'] [Category.{u} D] [Category.{u} D']
  {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
  {S : GrothendieckTopology D} {S' : GrothendieckTopology D'}
  {F : C ⥤ D} {G : C' ⥤ D'} {E : C' ⥤ C} {P : D' ⥤ D}
  [F.IsContinuous J S] [G.IsContinuous J' S'] [E.IsContinuous J' J] [P.IsContinuous S' S]
  (e : E ⋙ F ≅ G ⋙ P) (R : Type u) [CommRing R]

set_option hygiene false in
local notation "Mod" => ModuleCat.{u} R
set_option hygiene false in
local notation "F*" => F.sheafPushforwardContinuous Mod J S
set_option hygiene false in
local notation "G*" => G.sheafPushforwardContinuous Mod J' S'
set_option hygiene false in
local notation "E*" => E.sheafPushforwardContinuous Mod J' J
set_option hygiene false in
local notation "P*" => P.sheafPushforwardContinuous Mod S' S

/-- The direct-image comparison for a square of site functors. -/
def siteDirectImageSquareIso : F* ⋙ E* ≅ P* ⋙ G* := by
  haveI : (G ⋙ P).IsContinuous J' S := Functor.isContinuous_comp G P J' S' S
  exact Functor.sheafPushforwardContinuousComp' e Mod J' J S ≪≫
    (Functor.sheafPushforwardContinuousComp G P Mod J' S' S).symm

set_option hygiene false in
local notation "Ξ" => siteDirectImageSquareIso (J := J) (J' := J') (S := S) (S' := S') e R

/-- The comparison restricts a section along the inverse component of the
original square isomorphism. -/
theorem siteDirectImageSquareIso_hom_app (T : Sheaf S Mod) (U : C') :
    ((Ξ).hom.app T).hom.app (op U) =
      T.obj.map (e.inv.app U).op := by
  simp [siteDirectImageSquareIso, Functor.sheafPushforwardContinuousComp']

variable [HasWeakSheafify J Mod] [HasWeakSheafify J' Mod]
  [HasWeakSheafify S Mod] [HasWeakSheafify S' Mod]
  (M : Mod)

set_option hygiene false in
local notation "Cst(" T ")" => (constantSheaf T Mod).obj M
set_option hygiene false in
local notation "ι(" T ")" => toSheafify T ((Functor.const _).obj M)

/-- For maps of constant sheaves defined by the respective sheafification
units, the units commute with the direct-image square. -/
theorem constantUnit_siteDirectImageSquare
    (β : (E*).obj Cst(J) ≅ Cst(J')) (γ : (P*).obj Cst(S) ≅ Cst(S'))
    (η : Cst(J) ⟶ (F*).obj Cst(S)) (η' : Cst(J') ⟶ (G*).obj Cst(S'))
    (hβ : Functor.whiskerLeft E.op ι(J) ≫ β.hom.hom = ι(J'))
    (hγ : Functor.whiskerLeft P.op ι(S) ≫ γ.hom.hom = ι(S'))
    (hη : ι(J) ≫ η.hom = Functor.whiskerLeft F.op ι(S))
    (hη' : ι(J') ≫ η'.hom = Functor.whiskerLeft G.op ι(S')) :
    (E*).map η ≫ (Ξ).hom.app Cst(S) ≫ (G*).map γ.hom =
      β.hom ≫ η' := by
  let a := (E*).map η ≫ (Ξ).hom.app Cst(S) ≫ (G*).map γ.hom
  suffices ha : β.inv ≫ a = η' by
    change a = β.hom ≫ η'
    rw [← ha, Iso.hom_inv_id_assoc]
  apply Sheaf.hom_ext
  apply sheafify_hom_ext J' _ _ ((G*).obj Cst(S')).property
  have hβ' : ι(J') ≫ β.inv.hom = Functor.whiskerLeft E.op ι(J) := by
    rw [← hβ, Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id]
    exact Category.comp_id _
  change ι(J') ≫ β.inv.hom ≫ ((E*).map η).hom ≫
      ((Ξ).hom.app Cst(S)).hom ≫ ((G*).map γ.hom).hom =
    ι(J') ≫ η'.hom
  rw [← Category.assoc ι(J') β.inv.hom, hβ', hη']
  apply NatTrans.ext
  funext U
  let V := U.unop
  have hx := congr_app hη (op (E.obj V))
  have hy := congr_app hγ (op (G.obj V))
  have hnat := ι(S).naturality (e.inv.app V).op
  change ι(J).app (op (E.obj V)) ≫ η.hom.app (op (E.obj V)) =
    ι(S).app (op (F.obj (E.obj V))) at hx
  change ι(S).app (op (P.obj (G.obj V))) ≫ γ.hom.hom.app (op (G.obj V)) =
    ι(S').app (op (G.obj V)) at hy
  change 𝟙 M ≫ ι(S).app (op (P.obj (G.obj V))) =
    ι(S).app (op (F.obj (E.obj V))) ≫ Cst(S).obj.map (e.inv.app V).op at hnat
  change ι(J).app (op (E.obj V)) ≫ η.hom.app (op (E.obj V)) ≫
      ((Ξ).hom.app Cst(S)).hom.app (op V) ≫
      γ.hom.hom.app (op (G.obj V)) = ι(S').app (op (G.obj V))
  rw [siteDirectImageSquareIso_hom_app, ← Category.assoc, ← Category.assoc, hx,
    ← hnat, Category.id_comp, hy]

end Langlands.Shimura.Coefficients.SiteInverseImage
