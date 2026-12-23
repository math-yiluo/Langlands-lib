import Langlands.Ngo.Hitchin.DiscActionComparison

/-! # Individual restrictions in indexed patching -/

noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.Bicategory
open Langlands.AlgebraicGeometry.Stacks.Coproduct

namespace Langlands.Ngo.Hitchin.DiscFrames

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

variable {S : Scheme.{u}} (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v,w})

/-- Restrictions of a global object with coherent identifications for composite maps. -/
structure Restrictions where
  obj : ∀ X : Over S, F.obj (.mk (op X))
  cmp : ∀ {X Y : Over S} (f : X ⟶ Y), (F.map f.op.toLoc).toFunctor.obj (obj Y) ≅ obj X
  comp : ∀ {X Y Z : Over S} (f : X ⟶ Y) (g : Y ⟶ Z),
    (Cat.Hom.toNatIso (F.mapComp g.op.toLoc f.op.toLoc)).hom.app (obj Z) ≫
      (F.map f.op.toLoc).toFunctor.map (cmp g).hom ≫ (cmp f).hom = (cmp (f ≫ g)).hom

namespace Restrictions
variable {F} (A : Restrictions F) {U D K : Over S} (i : K ⟶ U) (j : K ⟶ D)

/-- Transition between direct restrictions through the two branches. -/
def transition := (A.cmp i).hom ≫ (A.cmp j).inv

private theorem comp' {X Y Z : Over S} (f : X ⟶ Y) (g : Y ⟶ Z) (t : X ⟶ Z)
    (h : f ≫ g = t) :
    (Cat.Hom.toNatIso (F.mapComp' g.op.toLoc f.op.toLoc t.op.toLoc
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, h]))).hom.app (A.obj Z) ≫
      (F.map f.op.toLoc).toFunctor.map (A.cmp g).hom ≫ (A.cmp f).hom = (A.cmp t).hom := by
  subst t
  erw [Pseudofunctor.mapComp'_eq_mapComp F g.op.toLoc f.op.toLoc]
  exact A.comp f g

variable {ι : Type u} {V W : ι → Over S} (d : ∀ x, V x ⟶ D) (k : ∀ x, W x ⟶ K)
  (b : ∀ x, W x ⟶ V x) (comm : ∀ x, k x ≫ j = b x ≫ d x)

private theorem right_comp (x : ι) :
    ((compareRight F j d k b comm).hom.app (A.obj D)) x ≫
      (F.map (b x).op.toLoc).toFunctor.map (A.cmp (d x)).hom ≫ (A.cmp (b x)).hom =
      (F.map (k x).op.toLoc).toFunctor.map (A.cmp j).hom ≫ (A.cmp (k x)).hom := by
  let e := Cat.Hom.toNatIso (F.mapComp j.op.toLoc (k x).op.toLoc)
  change (e.inv.app (A.obj D) ≫ (Cat.Hom.toNatIso (F.mapComp' (d x).op.toLoc
    (b x).op.toLoc (k x ≫ j).op.toLoc
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, comm]))).hom.app (A.obj D)) ≫ _ = _
  rw [Category.assoc, A.comp' (b x) (d x) _ (comm x).symm, ← A.comp (k x) j]
  exact (e.app _).inv_hom_id_assoc _

variable (a : (F.map i.op.toLoc).toFunctor.obj (A.obj U) ⟶ (F.map j.op.toLoc).toFunctor.obj (A.obj D))
  (ha : a ≫ (A.cmp j).hom = (A.cmp i).hom)

/-- Start with the specified gluing before splitting the second piece. -/
def pieces : Comma (F.map i.op.toLoc).toFunctor (F.map j.op.toLoc).toFunctor := ⟨A.obj U, A.obj D, a⟩

include ha in
lemma split_transition (x : ι) :
    ((splitPatch F i j d k b comm).obj (A.pieces i j a)).hom x ≫
      (F.map (b x).op.toLoc).toFunctor.map (A.cmp (d x)).hom = A.transition (k x ≫ i) (b x) := by
  apply (cancel_mono (A.cmp (b x)).hom).mp
  unfold transition
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (((compareLeft F i k).hom.app (A.obj U)) x ≫ (F.map (k x).op.toLoc).toFunctor.map a ≫
    ((compareRight F j d k b comm).hom.app (A.obj D)) x) ≫ _ = _
  rw [Category.assoc, Category.assoc, A.right_comp j d k b comm,
    ← Category.assoc ((F.map (k x).op.toLoc).toFunctor.map a), ← Functor.map_comp, ha]
  exact A.comp (k x) i

/-- The modification obtained directly over an individual disc. -/
def direct {P : F.obj (.mk (op U))} (f : P ⟶ A.obj U) : StructuredArrow ((F.map i.op.toLoc).toFunctor.obj P) (F.map j.op.toLoc).toFunctor :=
  StructuredArrow.mk (Y := A.obj D) ((F.map i.op.toLoc).toFunctor.map f ≫ A.transition i j)

include ha in
/-- Splitting the second piece and then taking an individual modification
agrees with extracting the same modification by direct restriction. -/
def splitDisc {P : F.obj (.mk (op U))} (f : P ⟶ A.obj U) (x : ι) :
    separate (fun y => (F.map (k y ≫ i).op.toLoc).toFunctor)
      (fun y => (F.map (b y).op.toLoc).toFunctor) P (StructuredArrow.mk
      (Y := (splitPatch F i j d k b comm).obj (A.pieces i j a)) f) x ≅
    A.direct (k x ≫ i) (b x) f := by
  refine StructuredArrow.isoMk (A.cmp (d x)) ?_
  change ((F.map (k x ≫ i).op.toLoc).toFunctor.map f ≫ _) ≫ _ = _
  rw [Category.assoc]
  exact congrArg ((F.map (k x ≫ i).op.toLoc).toFunctor.map f ≫ ·)
    (A.split_transition i j d k b comm a ha x)

end Restrictions
end Langlands.Ngo.Hitchin.DiscFrames
