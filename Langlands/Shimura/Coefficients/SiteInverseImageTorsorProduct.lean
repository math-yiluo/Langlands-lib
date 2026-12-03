import Langlands.Shimura.Coefficients.SiteInverseImageProduct
import Langlands.Shimura.Coefficients.SiteTorsorStalk
import Mathlib.CategoryTheory.Sites.Point.Comap

/-! # Inverse image of product sheaves over finite torsors -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace Langlands.Shimura.Coefficients.SiteInverseImage

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {C D : Type*} [Category* C] [Category* D]
  {J : GrothendieckTopology C} {S : GrothendieckTopology D}
  (F : C ⥤ D) [F.IsContinuous J S]
  (R : Type u) [CommRing R]

set_option hygiene false in
local notation "Mod" => ModuleCat.{u} R
set_option hygiene false in
local notation "push" => F.sheafPushforwardContinuous Mod J S

variable {L : Sheaf J Mod ⥤ Sheaf S Mod} (adj : L ⊣ push)

section Stalk

variable [RepresentablyFlat F] (p : S.Point.{u}) (hF : CoverPreserving J S F)
  [InitiallySmall.{u} (F ⋙ p.fiber).Elements]

set_option hygiene false in
local notation "q" => p.comap F hF

/-- The stalk of the chosen inverse image is the stalk at the pulled-back point. -/
def inverseImageStalkIso : (q).sheafFiber (A := Mod) ≅ L ⋙ p.sheafFiber :=
  (q).skyscraperSheafAdjunction.leftAdjointUniq (adj.comp p.skyscraperSheafAdjunction)

/-- The stalk comparison takes a germ to the germ of the inverse-image adjunction unit. -/
@[reassoc] theorem toPresheafFiber_inverseImageStalkIso (H : Sheaf J Mod)
    (U : C) (t : (q).fiber.obj U) :
    (q).toPresheafFiber U t H.obj ≫ (inverseImageStalkIso F R adj p hF).hom.app H =
      (adj.unit.app H).hom.app (op U) ≫ p.toPresheafFiber (F.obj U) t (L.obj H).obj := by
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app (q).skyscraperSheafAdjunction
    (adj.comp p.skyscraperSheafAdjunction) H
  rw [← (adj.comp p.skyscraperSheafAdjunction).homEquiv_id H] at h
  rw [Adjunction.comp_homEquiv] at h
  change (q).skyscraperSheafAdjunction.homEquiv _ _
      ((inverseImageStalkIso F R adj p hF).hom.app H) =
    adj.homEquiv _ _ (p.skyscraperSheafAdjunction.homEquiv _ _
      (𝟙 (p.sheafFiber.obj (L.obj H)))) at h
  erw [Adjunction.homEquiv_unit adj] at h
  have e := congrArg (fun k : H ⟶ (q).skyscraperSheaf (p.sheafFiber.obj (L.obj H)) =>
    k.hom.app (op U) ≫ Pi.π (fun _ : (q).fiber.obj U => p.sheafFiber.obj (L.obj H)) t) h
  change ((q).skyscraperSheafAdjunction.homEquiv _ _
      ((inverseImageStalkIso F R adj p hF).hom.app H)).hom.app (op U) ≫ Pi.π _ t =
    (adj.unit.app H).hom.app (op U) ≫
      (p.skyscraperSheafAdjunction.homEquiv _ _ (𝟙 (p.sheafFiber.obj (L.obj H)))).hom.app
        (op (F.obj U)) ≫ Pi.π _ t at e
  have hl := (q).skyscraperSheafAdjunction_homEquiv_apply_hom (F := H)
    ((inverseImageStalkIso F R adj p hF).hom.app H)
  have hr := p.skyscraperSheafAdjunction_homEquiv_apply_hom (F := L.obj H)
    (𝟙 (p.sheafFiber.obj (L.obj H)))
  erw [hl, hr, GrothendieckTopology.Point.skyscraperPresheafHomEquiv_app_π,
    p.skyscraperPresheafHomEquiv_app_π (𝟙 (p.sheafFiber.obj (L.obj H))) (F.obj U) t,
    Category.comp_id] at e
  exact e

end Stalk

section Products

variable [HasBinaryProducts C] [HasBinaryProducts D]
  [PreservesLimitsOfShape (Discrete WalkingPair) F]

/-- On sections, the adjunction unit for the product sheaf followed by the product comparison
is the unit on the product object followed by the inverse product comparison. -/
@[reassoc] theorem unit_inverseImageProductMap_app (Y U : C) (H : Sheaf J Mod) :
    (adj.unit.app ((productSheaf J Y).obj H)).hom.app (op U) ≫
        (inverseImageProductMap F R adj Y H).hom.app (op (F.obj U)) =
      (adj.unit.app H).hom.app (op (Y ⨯ U)) ≫
        (L.obj H).obj.map (inv (prodComparison F Y U)).op := by
  have h := homEquiv_inverseImageProductMap F R adj Y H
  rw [Adjunction.homEquiv_unit] at h
  exact congrArg (fun f => f.hom.app (op U)) h

variable {G : Type u} [Group G] (Y : Action C G)

/-- Preservation of binary products takes a labelled deck graph to the same graph after
application of the site functor. -/
theorem torsorGraph_comp_inv_prodComparison (U : Over Y.V) (g : G) :
    torsorGraph ((F.mapAction G).obj Y) ((Over.post F).obj U) g ≫
        inv (prodComparison F Y.V U.left) =
      F.map (torsorGraph Y U g) := by
  rw [← cancel_mono (prodComparison F Y.V U.left), Category.assoc, IsIso.inv_hom_id,
    Category.comp_id]
  apply prod.hom_ext
  · simp only [torsorGraph, prod.lift_fst, Category.assoc]
    change F.map U.hom ≫ F.map (Y.ρ g).asHom = F.map (torsorGraph Y U g) ≫
      prodComparison F Y.V U.left ≫ (prod.fst : F.obj Y.V ⨯ F.obj U.left ⟶ _)
    rw [prodComparison_fst F Y.V U.left, ← F.map_comp, ← F.map_comp, torsorGraph,
      prod.lift_fst]
  · simp only [torsorGraph, prod.lift_snd, Category.assoc]
    change 𝟙 (F.obj U.left) = F.map (torsorGraph Y U g) ≫
      prodComparison F Y.V U.left ≫ (prod.snd : F.obj Y.V ⨯ F.obj U.left ⟶ _)
    rw [prodComparison_snd F Y.V U.left, ← F.map_comp, torsorGraph,
      prod.lift_snd, F.map_id]

variable [LocallySmall.{u} C] [LocallySmall.{u} D] [RepresentablyFlat F]
  (p : S.Point.{u}) (hF : CoverPreserving J S F) [InitiallySmall.{u} (F ⋙ p.fiber).Elements]

set_option hygiene false in
local notation "q" => p.comap F hF
set_option hygiene false in
local notation "Y'" => (F.mapAction G).obj Y

/-- The product comparison on stalks commutes with the projections indexed by deck graphs. -/
@[reassoc] theorem stalkGraphProjection_inverseImageProductMap
    (y : p.fiber.obj (F.obj Y.V)) (H : Sheaf J Mod) (g : G) :
    (inverseImageStalkIso F R adj p hF).hom.app ((productSheaf J Y.V).obj H) ≫
        p.sheafFiber.map (inverseImageProductMap F R adj Y.V H) ≫
        stalkGraphProjection p Y' y (L.obj H) g =
      stalkGraphProjection q Y y H g ≫ (inverseImageStalkIso F R adj p hF).hom.app H := by
  rw [← cancel_epi (restrictedStalkIso q y ((productSheaf J Y.V).obj H)).hom]
  apply ((q).over y).presheafFiber_hom_ext
  intro U t
  let V : Over (F.obj Y.V) := (Over.post F).obj U
  let v : (p.over y).fiber.obj V := ⟨t.val, t.property⟩
  erw [
    toPresheafFiber_restrictedStalkIso_assoc q y ((productSheaf J Y.V).obj H) U t,
    toPresheafFiber_restrictedStalkIso_assoc q y ((productSheaf J Y.V).obj H) U t]
  change (q).toPresheafFiber U.left t.val ((productSheaf J Y.V).obj H).obj ≫
      (inverseImageStalkIso F R adj p hF).hom.app ((productSheaf J Y.V).obj H) ≫
      p.sheafFiber.map (inverseImageProductMap F R adj Y.V H) ≫
        stalkGraphProjection p Y' y (L.obj H) g =
    (q).toPresheafFiber U.left t.val ((productSheaf J Y.V).obj H).obj ≫
      stalkGraphProjection q Y y H g ≫ (inverseImageStalkIso F R adj p hF).hom.app H
  erw [
    toPresheafFiber_inverseImageStalkIso_assoc F R adj p hF ((productSheaf J Y.V).obj H) U.left t.val,
    toPresheafFiber_stalkGraphProjection_assoc q Y y H g U t,
    toPresheafFiber_inverseImageStalkIso F R adj p hF H U.left t.val]
  erw [GrothendieckTopology.Point.toPresheafFiber_naturality_assoc,
    unit_inverseImageProductMap_app_assoc F R adj Y.V U.left H,
    toPresheafFiber_stalkGraphProjection p Y' y (L.obj H) g V v]
  simp only [← (L.obj H).obj.map_comp_assoc, ← op_comp]
  erw [torsorGraph_comp_inv_prodComparison F Y U g]
  exact ((adj.unit.app H).hom.naturality_assoc (torsorGraph Y U g).op
    (p.toPresheafFiber (F.obj U.left) t.val (L.obj H).obj)).symm

include hF in
/-- At any point admitting a lift into the cover, the product comparison on stalks is an
isomorphism for a finite torsor whose sections split on both sites. -/
theorem isIso_stalk_inverseImageProductMap [Finite G]
    (y : p.fiber.obj (F.obj Y.V))
    (hY : TorsorSectionSplitting (R := R) J Y) (hY' : TorsorSectionSplitting (R := R) S Y')
    (H : Sheaf J Mod) : IsIso (p.sheafFiber.map (inverseImageProductMap F R adj Y.V H)) := by
  let e := inverseImageStalkIso F R adj p hF
  let f := p.sheafFiber.map (inverseImageProductMap F R adj Y.V H)
  let sourceProjections := stalkGraphProjection q Y y H
  let targetProjections := stalkGraphProjection p Y' y (L.obj H)
  let s := Pi.lift sourceProjections
  let t := Pi.lift targetProjections
  have hs : IsIso s :=
    (Fan.nonempty_isLimit_iff_isIso_piLift _).mp ⟨stalkGraphFanIsLimit q Y y hY H⟩
  have ht : IsIso t :=
    (Fan.nonempty_isLimit_iff_isIso_piLift _).mp ⟨stalkGraphFanIsLimit p Y' y hY' (L.obj H)⟩
  let c := CategoryTheory.Limits.Pi.map (fun _ : G => e.hom.app H)
  have hc : IsIso c := by
    dsimp only [c, CategoryTheory.Limits.Pi.map]
    let i : Discrete.functor (fun _ : G => (q).sheafFiber.obj H) ≅
        Discrete.functor (fun _ : G => p.sheafFiber.obj (L.obj H)) :=
      Discrete.natIso (fun _ => e.app H)
    change IsIso (limMap i.hom)
    exact isIso_limMap i.hom
  have h : e.hom.app ((productSheaf J Y.V).obj H) ≫ f ≫ t = s ≫ c := by
    apply Pi.hom_ext
    intro g
    dsimp only [s, t, c]
    simp only [Category.assoc, Pi.lift_comp_π]
    erw [Pi.map_π, Pi.lift_comp_π_assoc]
    exact stalkGraphProjection_inverseImageProductMap F R adj Y p hF y H g
  have hcomp : IsIso (e.hom.app ((productSheaf J Y.V).obj H) ≫ f ≫ t) := by
    rw [h]
    exact @IsIso.comp_isIso _ _ _ _ _ s c hs hc
  have hft : IsIso (f ≫ t) :=
    @IsIso.of_isIso_comp_left _ _ _ _ _ (e.hom.app ((productSheaf J Y.V).obj H)) (f ≫ t)
      inferInstance hcomp
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ f t ht hft

end Products

end Langlands.Shimura.Coefficients.SiteInverseImage
