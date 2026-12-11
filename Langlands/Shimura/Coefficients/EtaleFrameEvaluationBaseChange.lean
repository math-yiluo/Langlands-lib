import Langlands.Shimura.Coefficients.EtaleInverseImageConstantProduct
import Langlands.Shimura.Coefficients.EtaleInverseImageFrameEvaluation

/-! # Sheaf evaluation in a frame and base change -/

noncomputable section

namespace Langlands.Shimura.Coefficients

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open Langlands.Geometry EtaleDerivedSections EtaleInverseImage

universe u

set_option autoImplicit false
set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

variable {R : Type u} [CommRing R] {G : Type u} [Group G]
variable {X S T : Scheme.{u}}

local notation "I[" f "]" => inverseImage f R
local notation "Mod" => ModuleCat.{u} R
local notation "Const" S:max => constantSheaf (Scheme.smallEtaleTopology S) Mod
local notation "B[" f "," Y "]" => (etaleTorsorPullbackFunctor f G).obj Y

/-- Evaluate sections of the inverse image of an associated sheaf in a frame
of the pulled-back cover. This is a map of sheaves to the constant coefficients. -/
def inverseImageAssociatedFrameEvaluation (f : S ⟶ X)
    (Y : Action X.Etale G) (M : Action Mod G) {t : S.Etale} (ht : IsTerminal t)
    (b : t ⟶ (B[f,Y]).V) :
    I[f].obj ((etaleAssociatedFunctor X Y).obj M) ⟶ (Const S).obj M.V :=
  I[f].map (etaleAssociatedInclusion X Y M) ≫ inverseImageConstantProductMap f R Y.V M.V ≫
    coverPullback S.smallEtaleTopology b ((Const S).obj M.V) ≫
    (productSheafTerminalIso R ht).hom.app ((Const S).obj M.V)

theorem inverseImageAssociatedFrameEvaluation_hom_app (f : S ⟶ X)
    (Y : Action X.Etale G) (M : Action Mod G) {t : S.Etale} (ht : IsTerminal t)
    (b : t ⟶ (B[f,Y]).V) (Q : S.Etale) :
    (inverseImageAssociatedFrameEvaluation f Y M ht b).hom.app (op Q) =
      inverseImageAssociatedSectionEvaluation f Y M (ht.from Q ≫ b) := by
  let F := (Const S).obj M.V
  have h := inverseImageConstantAssociatedMap_inclusion f R Y M
  change (inverseImageConstantAssociatedMap f R Y).app M ≫ etaleAssociatedInclusion S (B[f,Y]) M =
    I[f].map (etaleAssociatedInclusion X Y M) ≫ inverseImageConstantProductMap f R Y.V M.V at h
  rw [inverseImageAssociatedFrameEvaluation, ← Category.assoc, ← Category.assoc, ← h]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc,
    inverseImageAssociatedSectionEvaluation, etaleAssociatedSectionEvaluation]
  change _ ≫ (_ ≫ F.obj.map (prod.map b (𝟙 Q)).op ≫
    F.obj.map (prod.lift (ht.from Q) (𝟙 Q)).op) = _
  rw [← F.obj.map_comp, ← op_comp, prod.lift_map, Category.comp_id]

private theorem inverseImageFrameProjection (s : T ⟶ S) {V t : S.Etale} (b : t ⟶ V)
    (ht : IsTerminal t) (ht' : IsTerminal ((etaleObjectPullback s).obj t)) (N : Mod) :
    I[s].map (coverPullback S.smallEtaleTopology b ((Const S).obj N) ≫
        (productSheafTerminalIso R ht).hom.app ((Const S).obj N)) ≫
      (inverseImageConstantIso s R).hom.app N =
    inverseImageConstantProductMap s R V N ≫
      coverPullback T.smallEtaleTopology ((etaleObjectPullback s).map b) ((Const T).obj N) ≫
      (productSheafTerminalIso R ht').hom.app ((Const T).obj N) := by
  let F := (Const S).obj N
  let e := (inverseImageConstantIso s R).hom.app N
  let P := productSheaf (R := R) T.smallEtaleTopology ((etaleObjectPullback s).obj t)
  have he : P.map e ≫ (productSheafTerminalIso R ht').hom.app ((Const T).obj N) =
      (productSheafTerminalIso R ht').hom.app (I[s].obj F) ≫ e :=
    (productSheafTerminalIso R ht').hom.naturality e
  simp only [inverseImageConstantProductMap, Functor.map_comp, Category.assoc]
  rw [← coverPullback_natural_assoc, he,
    ← inverseImageProductSheafMap_coverPullback_assoc,
    reassoc_of% (inverseImageProductSheafMap_terminal s R ht ht' F)]

/-- Inverse image of a sheaf evaluation is evaluation in the pullback frame,
using the canonical comparisons for the composite cover and the constants. -/
theorem inverseImageAssociatedFrameEvaluation_comp
    (f : S ⟶ X) (s : T ⟶ S) (Y : Action X.Etale G) (M : Action Mod G)
    {t : S.Etale} (ht : IsTerminal t)
    (ht' : IsTerminal ((etaleObjectPullback s).obj t))
    (b : t ⟶ (B[f,Y]).V) (b' : (etaleObjectPullback s).obj t ⟶ (B[s ≫ f,Y]).V)
    (hb : b' ≫ (etaleObjectPullbackComp f s).hom.app Y.V = (etaleObjectPullback s).map b) :
    I[s].map (inverseImageAssociatedFrameEvaluation f Y M ht b) ≫
        (inverseImageConstantIso s R).hom.app M.V =
      (inverseImageComp R f s).hom.app ((etaleAssociatedFunctor X Y).obj M) ≫
        inverseImageAssociatedFrameEvaluation (s ≫ f) Y M ht' b' := by
  unfold inverseImageAssociatedFrameEvaluation
  rw [Functor.map_comp, Category.assoc, Functor.map_comp, Category.assoc,
    inverseImageFrameProjection s b ht ht' M.V]
  have hn := (inverseImageComp R f s).hom.naturality (etaleAssociatedInclusion X Y M)
  change I[s].map (I[f].map (etaleAssociatedInclusion X Y M)) ≫
      (inverseImageComp R f s).hom.app
        ((productSheaf X.smallEtaleTopology Y.V).obj ((Const X).obj M.V)) =
    (inverseImageComp R f s).hom.app ((etaleAssociatedFunctor X Y).obj M) ≫
      I[s ≫ f].map (etaleAssociatedInclusion X Y M) at hn
  rw [← reassoc_of% hn, inverseImageConstantProductMap_comp_assoc]
  rw [← coverPullback_comp_assoc, hb]
  rfl

end Langlands.Shimura.Coefficients
