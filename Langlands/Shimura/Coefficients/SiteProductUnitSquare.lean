import Langlands.Shimura.Coefficients.SitePostProductSections
import Langlands.Shimura.Coefficients.SiteInverseImageProduct

/-! # The product section unit in a commutative square of sites -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.Coefficients.SiteInverseImage

variable {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
  {J : GrothendieckTopology C} {S : GrothendieckTopology D}
  (F : C ⥤ D) [F.IsContinuous J S]
  [HasBinaryProducts C] [HasBinaryProducts D] [PreservesLimitsOfShape (Discrete WalkingPair) F]
  (R : Type u) [CommRing R]

set_option hygiene false in
local notation "Mod" => ModuleCat.{u} R
set_option hygiene false in
local notation "F*" => F.sheafPushforwardContinuous Mod J S

/-- A coefficient unit induces a unit on product section sheaves. -/
def siteProductUnit (U : C) {A : Sheaf J Mod} {T : Sheaf S Mod}
    (η : A ⟶ (F*).obj T) :
    (productSheaf J U).obj A ⟶ (F*).obj ((productSheaf S (F.obj U)).obj T) :=
  (productSheaf J U).map η ≫ (directImageProductIso F R U).hom.app T

/-- The product section unit is natural in restriction of its cover. -/
@[reassoc]
theorem siteProductUnit_coverPullback {U V : C} (a : V ⟶ U)
    {A : Sheaf J Mod} {T : Sheaf S Mod} (η : A ⟶ (F*).obj T) :
    coverPullback J a A ≫ siteProductUnit F R V η =
      siteProductUnit F R U η ≫ (F*).map (coverPullback S (F.map a) T) := by
  simp only [siteProductUnit, Category.assoc]
  rw [coverPullback_natural_assoc, directImageProductIso_coverPullback]

/-- A commutative square of coefficient units induces the corresponding
square of product section units. -/
@[reassoc]
theorem siteProductUnit_naturality (U : C) {A A' : Sheaf J Mod} {T T' : Sheaf S Mod}
    (η : A ⟶ (F*).obj T) (η' : A' ⟶ (F*).obj T')
    (a : A ⟶ A') (c : T ⟶ T') (h : a ≫ η' = η ≫ (F*).map c) :
    (productSheaf J U).map a ≫ siteProductUnit F R U η' =
      siteProductUnit F R U η ≫ (F*).map ((productSheaf S (F.obj U)).map c) := by
  simp only [siteProductUnit, Category.assoc]
  rw [← Functor.map_comp_assoc, h, Functor.map_comp, Category.assoc]
  exact congrArg (((productSheaf J U).map η) ≫ ·) ((directImageProductIso F R U).hom.naturality c)

variable {C' D' : Type (u + 1)} [Category.{u} C'] [Category.{u} D']
  {J' : GrothendieckTopology C'} {S' : GrothendieckTopology D'}
  {G : C' ⥤ D'} {E : C' ⥤ C} {P : D' ⥤ D}
  [G.IsContinuous J' S'] [E.IsContinuous J' J] [P.IsContinuous S' S]
  [HasBinaryProducts C'] [HasBinaryProducts D'] [PreservesLimitsOfShape (Discrete WalkingPair) G]
  (θ : E ⋙ F ≅ G ⋙ P)

set_option hygiene false in
local notation "G*" => G.sheafPushforwardContinuous Mod J' S'
set_option hygiene false in
local notation "E*" => E.sheafPushforwardContinuous Mod J' J
set_option hygiene false in
local notation "P*" => P.sheafPushforwardContinuous Mod S' S
set_option hygiene false in
local notation "Ξ" => siteDirectImageSquareIso (J := J) (J' := J') (S := S) (S' := S') θ R

variable {U : C} {V : C'} (b : E.obj V ⟶ U)

set_option hygiene false in
local notation "bd" => θ.inv.app V ≫ F.map b
set_option hygiene false in
local notation "Q(" J "," U ")" => productSheaf (R := R) J U

private theorem sitePostProductHom_square_inv (W : C') :
    P.map (inv (prodComparison G V W)) ≫ θ.inv.app (V ⨯ W) ≫ F.map (sitePostProductHom E b W) =
      sitePostProductHom P bd (G.obj W) ≫ prod.map (𝟙 (F.obj U)) (θ.inv.app W) ≫
        inv (prodComparison F U (E.obj W)) := by
  apply (cancel_mono (prodComparison F U (E.obj W))).mp
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [sitePostProductHom_square P θ b W, Iso.inv_hom_id_app_assoc, ← P.map_comp_assoc,
    IsIso.inv_hom_id, P.map_id, Category.id_comp]

variable {A : Sheaf J Mod} {A' : Sheaf J' Mod} {T : Sheaf S Mod} {T' : Sheaf S' Mod}
  (β : (E*).obj A ⟶ A') (γ : (P*).obj T ⟶ T')
  (η : A ⟶ (F*).obj T) (η' : A' ⟶ (G*).obj T')

/-- Commutation of two coefficient units with the direct-image square gives
commutation on product sections for a lifted cover map. -/
theorem siteProductUnit_square
    (hη : (E*).map η ≫ (Ξ).hom.app T ≫ (G*).map γ = β ≫ η') :
    (E*).map (siteProductUnit F R U η) ≫ (Ξ).hom.app ((Q(S,F.obj U)).obj T) ≫
        (G*).map (sitePostProductSheafMap P R bd T ≫ (Q(S',G.obj V)).map γ) =
      sitePostProductSheafMap E R b A ≫ (Q(J',V)).map β ≫ siteProductUnit G R V η' := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  let w := W.unop
  let y := V ⨯ w
  let pa := sitePostProductHom E b w
  let pg := sitePostProductHom P bd (G.obj w)
  let cF := prodComparison F U (E.obj w)
  let cG := prodComparison G V w
  let d := prod.map (𝟙 (F.obj U)) (θ.inv.app w)
  have he := congrArg (fun r => r.hom.app (op y)) hη
  change η.hom.app (op (E.obj y)) ≫ ((Ξ).hom.app T).hom.app (op y) ≫
    γ.hom.app (op (G.obj y)) = β.hom.app (op y) ≫ η'.hom.app (op y) at he
  rw [siteDirectImageSquareIso_hom_app] at he
  change (η.hom.app (op (U ⨯ E.obj w)) ≫ T.obj.map (inv cF).op) ≫
    ((Ξ).hom.app ((Q(S,F.obj U)).obj T)).hom.app (op w) ≫
      T.obj.map pg.op ≫ γ.hom.app (op (G.obj V ⨯ G.obj w)) =
    A.obj.map pa.op ≫ β.hom.app (op y) ≫ η'.hom.app (op y) ≫ T'.obj.map (inv cG).op
  rw [siteDirectImageSquareIso_hom_app]
  change (η.hom.app (op (U ⨯ E.obj w)) ≫ T.obj.map (inv cF).op) ≫
    T.obj.map d.op ≫ T.obj.map pg.op ≫ γ.hom.app (op (G.obj V ⨯ G.obj w)) = _
  rw [← Category.assoc (β.hom.app (op y)), ← he]
  simp only [Category.assoc]
  have hn := η.hom.naturality pa.op
  change A.obj.map pa.op ≫ η.hom.app (op (E.obj y)) =
    η.hom.app (op (U ⨯ E.obj w)) ≫ T.obj.map (F.map pa).op at hn
  have hg := γ.hom.naturality (inv cG).op
  change T.obj.map (P.map (inv cG)).op ≫ γ.hom.app (op (G.obj V ⨯ G.obj w)) =
    γ.hom.app (op (G.obj y)) ≫ T'.obj.map (inv cG).op at hg
  rw [reassoc_of% hn, ← hg]
  simp only [← Functor.map_comp_assoc, ← op_comp]
  have h := sitePostProductHom_square_inv F θ b w
  simpa only [Category.assoc] using congrArg (fun k => η.hom.app (op (U ⨯ E.obj w)) ≫
    T.obj.map k.op ≫ γ.hom.app (op (G.obj V ⨯ G.obj w))) h.symm

end Langlands.Shimura.Coefficients.SiteInverseImage
