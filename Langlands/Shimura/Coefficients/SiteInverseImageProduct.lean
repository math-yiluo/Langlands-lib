import Langlands.Shimura.Coefficients.CrossCover
import Mathlib.CategoryTheory.Sites.Pullback

/-! # The product-sheaf comparison for a continuous functor of sites -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace Langlands.Shimura.Coefficients.SiteInverseImage

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {C D : Type*} [Category* C] [Category* D] [HasBinaryProducts C] [HasBinaryProducts D]
  {J : GrothendieckTopology C} {S : GrothendieckTopology D}
  (F : C ⥤ D) [F.IsContinuous J S] [PreservesLimitsOfShape (Discrete WalkingPair) F]
  (R : Type u) [CommRing R]

set_option hygiene false in
local notation "Mod" => ModuleCat.{u} R
set_option hygiene false in
local notation "push" => F.sheafPushforwardContinuous Mod J S

/-- Direct image commutes with the sheaf of sections over the product with an object. -/
def directImageProductIso (Y : C) :
    push ⋙ productSheaf J Y ≅ productSheaf S (F.obj Y) ⋙ push :=
  NatIso.ofComponents
    (fun H => ObjectProperty.isoMk _
      (NatIso.ofComponents
        (fun U => H.obj.mapIso (asIso (prodComparison F Y U.unop)).symm.op)
        (fun {U U'} b => by
          change H.obj.map (F.map (prod.map (𝟙 Y) b.unop)).op ≫
              H.obj.map (inv (prodComparison F Y U'.unop)).op =
            H.obj.map (inv (prodComparison F Y U.unop)).op ≫
              H.obj.map (prod.map (𝟙 (F.obj Y)) (F.map b.unop)).op
          rw [← H.obj.map_comp, ← H.obj.map_comp, ← op_comp, ← op_comp,
            prodComparison_inv_natural, CategoryTheory.Functor.map_id])))
    (fun {H H'} a => by
      apply Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      exact (a.hom.naturality _).symm)

/-- The direct-image comparison commutes with restriction along maps of cover objects. -/
@[reassoc] theorem directImageProductIso_coverPullback {Y Z : C} (a : Z ⟶ Y)
    (H : Sheaf S Mod) :
    coverPullback J a ((push).obj H) ≫ (directImageProductIso F R Z).hom.app H =
      (directImageProductIso F R Y).hom.app H ≫
        (push).map (coverPullback S (F.map a) H) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  change H.obj.map (F.map (prod.map a (𝟙 U.unop))).op ≫
      H.obj.map (inv (prodComparison F Z U.unop)).op =
    H.obj.map (inv (prodComparison F Y U.unop)).op ≫
      H.obj.map (prod.map (F.map a) (𝟙 (F.obj U.unop))).op
  rw [← H.obj.map_comp, ← H.obj.map_comp, ← op_comp, ← op_comp,
    prodComparison_inv_natural, CategoryTheory.Functor.map_id]

variable {L : Sheaf J Mod ⥤ Sheaf S Mod} (adj : L ⊣ push)

/-- Inverse image of the sheaf of sections over `Y` maps to the sheaf of sections over `F(Y)`
with the inverse-image coefficients. -/
def inverseImageProductMap (Y : C) (H : Sheaf J Mod) :
    L.obj ((productSheaf J Y).obj H) ⟶ (productSheaf S (F.obj Y)).obj (L.obj H) :=
  (adj.homEquiv _ _).symm
    ((productSheaf J Y).map (adj.unit.app H) ≫ (directImageProductIso F R Y).hom.app (L.obj H))

@[simp] theorem homEquiv_inverseImageProductMap (Y : C) (H : Sheaf J Mod) :
    adj.homEquiv _ _ (inverseImageProductMap F R adj Y H) =
      (productSheaf J Y).map (adj.unit.app H) ≫ (directImageProductIso F R Y).hom.app (L.obj H) :=
  Equiv.apply_symm_apply _ _

/-- The inverse-image comparison is natural in the coefficient sheaf. -/
@[reassoc] theorem inverseImageProductMap_natural (Y : C) {H H' : Sheaf J Mod} (a : H ⟶ H') :
    L.map ((productSheaf J Y).map a) ≫ inverseImageProductMap F R adj Y H' =
      inverseImageProductMap F R adj Y H ≫ (productSheaf S (F.obj Y)).map (L.map a) := by
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    homEquiv_inverseImageProductMap, homEquiv_inverseImageProductMap]
  have h₁ := (directImageProductIso (J := J) F R Y).hom.naturality (L.map a)
  have h₂ := adj.unit.naturality a
  simp only [Functor.comp_map, Functor.id_map] at h₁ h₂
  rw [← Functor.map_comp_assoc, h₂, Functor.map_comp, Category.assoc, h₁, Category.assoc]

/-- The inverse-image comparison commutes with cover refinements and deck transformations. -/
@[reassoc] theorem inverseImageProductMap_coverPullback {Y Z : C} (a : Z ⟶ Y) (H : Sheaf J Mod) :
    L.map (coverPullback J a H) ≫ inverseImageProductMap F R adj Z H =
      inverseImageProductMap F R adj Y H ≫ coverPullback S (F.map a) (L.obj H) := by
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    homEquiv_inverseImageProductMap, homEquiv_inverseImageProductMap, coverPullback_natural_assoc]
  erw [directImageProductIso_coverPullback (J := J) F R a (L.obj H)]
  exact (Category.assoc _ _ _).symm

/-- Inverse image takes the constant sheaf functor to the constant sheaf functor when the
site functor takes a terminal object to a terminal object. -/
def inverseImageConstantIso [HasWeakSheafify J Mod] [HasWeakSheafify S Mod]
    {t : C} (ht : IsTerminal t) (hFt : IsTerminal (F.obj t)) :
    constantSheaf J Mod ⋙ L ≅ constantSheaf S Mod :=
  ((constantSheafAdj J Mod ht).comp adj).leftAdjointUniq
    (constantSheafAdj S Mod hFt)

end Langlands.Shimura.Coefficients.SiteInverseImage
