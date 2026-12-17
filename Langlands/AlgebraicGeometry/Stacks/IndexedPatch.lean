import Langlands.AlgebraicGeometry.Stacks.Coproduct
import Langlands.CategoryTheory.Sites.PseudofunctorHomLift
import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.Pi.Basic

/-! # From patches on coproducts to componentwise patches -/

noncomputable section
universe u v w

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Opposite AlgebraicGeometry
open Langlands.CategoryTheory.PseudofunctorHomLift

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.AlgebraicGeometry.Stacks.Coproduct

variable {S : Scheme.{u}} (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v, w})
  {ι : Type u}

/-- The component restriction equivalence also holds when the stack axiom
is stated after raising morphisms to a larger universe. -/
theorem restrict_of_homLift {T : Over S} {V : ι → Over S} (j : ∀ i, V i ⟶ T)
    (hc : IsColimit (Cofan.mk T.left (fun i => (j i).left)))
    (hF : (homLift.{u+1} F).IsStack (Scheme.fppfTopology.over S)) :
    (restrict F j).IsEquivalence := by
  let e : F.obj (.mk (op T)) ≌ ULiftHom.{u+1} (F.obj (.mk (op T))) := ULiftHom.equiv
  let d : (∀ i, ULiftHom.{u+1} (F.obj (.mk (op (V i))))) ≌
      (∀ i, F.obj (.mk (op (V i)))) := Equivalence.pi (fun _ => ULiftHom.equiv.symm)
  have := restrict_isEquivalence (homLift.{u+1} F) j hc
  change (e.functor ⋙ restrict (homLift.{u+1} F) j ⋙ d.functor).IsEquivalence
  infer_instance

variable {U D K : Over S} (i : K ⟶ U) (j : K ⟶ D)
  {V W : ι → Over S} (d : ∀ x, V x ⟶ D) (k : ∀ x, W x ⟶ K)
  (b : ∀ x, W x ⟶ V x) (comm : ∀ x, k x ≫ j = b x ≫ d x)

/-- An object on the common piece, one on each of the other pieces and
an arrow on each overlap. The arrows are invertible for groupoid fibres. -/
abbrev IndexedPatch :=
  Comma (Functor.pi' (fun x => (F.map (k x ≫ i).op.toLoc).toFunctor))
    (Functor.pi (fun x => (F.map (b x).op.toLoc).toFunctor))

def compareLeft :
    𝟭 (F.obj (.mk (op U))) ⋙ Functor.pi' (fun x => (F.map (k x ≫ i).op.toLoc).toFunctor) ≅
      (F.map i.op.toLoc).toFunctor ⋙ restrict F k :=
  NatIso.pi' (fun x => Cat.Hom.toNatIso (F.mapComp i.op.toLoc (k x).op.toLoc))

def compareRight (comm : ∀ x, k x ≫ j = b x ≫ d x) :
    (F.map j.op.toLoc).toFunctor ⋙ restrict F k ≅
      restrict F d ⋙ Functor.pi (fun x => (F.map (b x).op.toLoc).toFunctor) :=
  NatIso.pi' (fun x => Cat.Hom.toNatIso
    ((F.mapComp j.op.toLoc (k x).op.toLoc).symm ≪≫
      F.mapComp' (d x).op.toLoc (b x).op.toLoc (j.op.toLoc ≫ (k x).op.toLoc)
        (by rw [← Quiver.Hom.comp_toLoc, ← Quiver.Hom.comp_toLoc, ← op_comp, ← op_comp, comm])))

/-- Split the second piece and the overlap into corresponding components.
The first piece is unchanged. -/
def splitPatch : Comma (F.map i.op.toLoc).toFunctor (F.map j.op.toLoc).toFunctor ⥤
    IndexedPatch F i k b :=
  Comma.map (compareLeft F i k).hom (compareRight F j d k b comm).hom

/-- Componentwise patching is equivalent to patching over the disjoint unions. -/
def splitEquivalence (hd : IsColimit (Cofan.mk D.left (fun x => (d x).left)))
    (hk : IsColimit (Cofan.mk K.left (fun x => (k x).left)))
    (hF : (homLift.{u+1} F).IsStack (Scheme.fppfTopology.over S)) :
    Comma (F.map i.op.toLoc).toFunctor (F.map j.op.toLoc).toFunctor ≌
      IndexedPatch F i k b := by
  have := restrict_of_homLift F d hd hF
  have := restrict_of_homLift F k hk hF
  have : (splitPatch F i j d k b comm).IsEquivalence := by
    unfold splitPatch
    infer_instance
  exact (splitPatch F i j d k b comm).asEquivalence

end Langlands.AlgebraicGeometry.Stacks.Coproduct
