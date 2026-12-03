import Langlands.Shimura.Coefficients.TorsorSectionSplittingStatement
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Limits.Preserves.Presheaf
import Mathlib.CategoryTheory.Sites.Point.Over

/-! # Stalks of the sheaves of sections on finite torsors -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace Langlands.Shimura.Coefficients

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  (p : J.Point.{u}) [LocallySmall.{u} C]
  {R : Type u} [CommRing R]

set_option hygiene false in
local notation "Mod" => ModuleCat.{u} R

section Restriction

variable {Y : C} (y : p.fiber.obj Y)

/-- Forget the arrow to the chosen lift in the category of pointed neighborhoods. -/
private def overElementsForget : (p.over y).fiber.Elements ⥤ p.fiber.Elements :=
  (FunctorToTypes.fromOverFunctorElementsEquivalence p.fiber y).functor ⋙
    Over.forget (p.fiber.elementsMk Y y)

private instance : (overElementsForget p y).Initial := by
  unfold overElementsForget
  infer_instance

/-- A stalk of a restricted sheaf at a lift of the point is the original stalk. -/
def restrictedStalkIso (H : Sheaf J Mod) :
    (p.over y).sheafFiber.obj ((J.overPullback Mod Y).obj H) ≅ p.sheafFiber.obj H :=
  Functor.Final.colimitIso (overElementsForget p y).op ((Functor.Elements.π p.fiber).op ⋙ H.obj)

/-- The stalk isomorphism takes a germ in the slice to its germ in the original site. -/
@[reassoc] theorem toPresheafFiber_restrictedStalkIso (H : Sheaf J Mod)
    (U : Over Y) (t : (p.over y).fiber.obj U) :
    (p.over y).toPresheafFiber U t ((J.overPullback Mod Y).obj H).obj ≫
        (restrictedStalkIso p y H).hom =
      p.toPresheafFiber U.left t.val H.obj :=
  Functor.Final.ι_colimitIso_hom (overElementsForget p y).op
    ((Functor.Elements.π p.fiber).op ⋙ H.obj) (op ((p.over y).fiber.elementsMk U t))

end Restriction

variable [HasBinaryProducts C] {G : Type u} [Group G] (Y : Action C G)

/-- The graph in `Y × U` of a map `U → Y` after translation by a deck transformation. -/
def torsorGraph (U : Over Y.V) (g : G) : U.left ⟶ Y.V ⨯ U.left :=
  prod.lift (U.hom ≫ (Y.ρ g).asHom) (𝟙 U.left)

/-- Restrict sections along a labelled graph after localizing the site at the cover. -/
def restrictedGraphProjection (H : Sheaf J Mod) (g : G) :
    (J.overPullback Mod Y.V).obj ((productSheaf J Y.V).obj H) ⟶
      (J.overPullback Mod Y.V).obj H where
  hom.app U := H.obj.map (torsorGraph Y U.unop g).op
  hom.naturality {U V} f := by
    change H.obj.map (prod.map (𝟙 Y.V) f.unop.left).op ≫
        H.obj.map (torsorGraph Y V.unop g).op =
      H.obj.map (torsorGraph Y U.unop g).op ≫ H.obj.map f.unop.left.op
    rw [← H.obj.map_comp, ← H.obj.map_comp, ← op_comp, ← op_comp]
    congr 2
    apply prod.hom_ext <;> simp [torsorGraph, Over.w_assoc]

/-- After localization at the torsor, the labelled graphs give a product of the
restricted coefficient sheaves. -/
def restrictedGraphFanIsLimit (hY : TorsorSectionSplitting (R := R) J Y) (H : Sheaf J Mod) :
    IsLimit (Fan.mk ((J.overPullback Mod Y.V).obj ((productSheaf J Y.V).obj H))
      (restrictedGraphProjection Y H)) := by
  apply isLimitOfReflects (sheafToPresheaf (J.over Y.V) Mod)
  apply evaluationJointlyReflectsLimits
  intro U
  apply isLimitOfReflects (forget Mod)
  refine Classical.choice ((Types.isLimit_iff_bijective_sectionOfCone _).2 ?_)
  have hb := hY H U.unop
  constructor
  · intro a b hab
    apply hb.1
    funext g
    exact congrArg (fun s => s.1 ⟨g⟩) hab
  · intro s
    obtain ⟨a, ha⟩ := hb.2 (fun g => s.1 ⟨g⟩)
    refine ⟨a, Subtype.ext (funext fun ⟨g⟩ => ?_)⟩
    exact congrFun ha g

variable (y : p.fiber.obj Y.V)

/-- The projection on stalks indexed by a deck graph at the chosen lift. -/
def stalkGraphProjection (H : Sheaf J Mod) (g : G) :
    p.sheafFiber.obj ((productSheaf J Y.V).obj H) ⟶ p.sheafFiber.obj H :=
  (restrictedStalkIso p y ((productSheaf J Y.V).obj H)).inv ≫
    (p.over y).sheafFiber.map (restrictedGraphProjection Y H g) ≫
      (restrictedStalkIso p y H).hom

/-- A germ represented on a neighborhood that maps to the lift is projected by the
restriction along the corresponding graph in that neighborhood. -/
@[reassoc] theorem toPresheafFiber_stalkGraphProjection (H : Sheaf J Mod) (g : G)
    (U : Over Y.V) (t : (p.over y).fiber.obj U) :
    p.toPresheafFiber U.left t.val ((productSheaf J Y.V).obj H).obj ≫
        stalkGraphProjection p Y y H g =
      H.obj.map (torsorGraph Y U g).op ≫ p.toPresheafFiber U.left t.val H.obj := by
  rw [← toPresheafFiber_restrictedStalkIso p y ((productSheaf J Y.V).obj H) U t,
    stalkGraphProjection, Category.assoc, Iso.hom_inv_id_assoc]
  erw [GrothendieckTopology.Point.toPresheafFiber_naturality_assoc]
  exact congrArg (fun k => H.obj.map (torsorGraph Y U g).op ≫ k)
    (toPresheafFiber_restrictedStalkIso p y H U t)

/-- At a lift into a finite torsor the labelled graph projections form a product of
stalks of the coefficient sheaf. -/
def stalkGraphFanIsLimit [Finite G] (hY : TorsorSectionSplitting (R := R) J Y) (H : Sheaf J Mod) :
    IsLimit (Fan.mk (p.sheafFiber.obj ((productSheaf J Y.V).obj H))
      (stalkGraphProjection p Y y H)) := by
  haveI : Fintype G := Fintype.ofFinite G
  let Q := (p.over y).sheafFiber (A := Mod)
  have h := isLimitFanMkObjOfIsLimit Q (fun _ : G => (J.overPullback Mod Y.V).obj H)
    (restrictedGraphProjection Y H) (restrictedGraphFanIsLimit Y hY H)
  have : IsIso (Pi.lift (fun g => Q.map (restrictedGraphProjection Y H g))) :=
    (Fan.nonempty_isLimit_iff_isIso_piLift _).mp ⟨h⟩
  have hcomp : IsIso ((restrictedStalkIso p y ((productSheaf J Y.V).obj H)).inv ≫
      Pi.lift (fun g => Q.map (restrictedGraphProjection Y H g)) ≫
      CategoryTheory.Limits.Pi.map (fun _ : G => (restrictedStalkIso p y H).hom)) := by
    infer_instance
  have hlim : IsIso (Pi.lift (stalkGraphProjection p Y y H)) := by
    convert hcomp using 1
    apply Pi.hom_ext
    intro g
    simp only [Category.assoc, Pi.map_π, Pi.lift_comp_π,
      Pi.lift_comp_π_assoc, stalkGraphProjection, Q]
  exact Fan.isLimitOfIsIsoPiLift _ (hc := hlim)

end Langlands.Shimura.Coefficients
