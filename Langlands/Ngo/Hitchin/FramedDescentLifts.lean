import Langlands.Ngo.Hitchin.FramedDescentData

/-! # Projecting local frames to a descended torsor -/

noncomputable section
universe u t

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor.ArrowDescent
open Langlands.CategoryTheory.StackPullback

namespace Langlands.Ngo.Hitchin.MarkedTests

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

variable {B S : Scheme.{u}} (D : MarkedTests B S) {T U V : Over B}

abbrev Under (T : Over B) := D.F.obj (.mk (op T))

abbrev pull (a : U ⟶ T) (Z : D.Under T) : D.Under U :=
  (D.F.map a.op.toLoc).toFunctor.obj Z

/-- Project a local frame to the global torsor via an identification of its
underlying local torsor with the pullback. -/
def localFrame (a : U ⟶ T) (P : D.Framed U) (Z : D.Under T)
    (e : D.forget P ⟶ D.pull a Z) : U.left ⟶ (tor Z).X.left :=
  P.frame.left ≫ und e ≫ pr (D.L.map a) Z

lemma localFrame_over (a : U ⟶ T) (P : D.Framed U) (Z : D.Under T)
    (e : D.forget P ⟶ D.pull a Z) : D.localFrame a P Z e ≫ (tor Z).X.hom = a.left ≫ D.m T := by
  have h : pr (D.L.map a) Z ≫ (tor Z).X.hom = (tor (D.pull a Z)).X.hom ≫ (D.L.map a).left :=
    Limits.pullback.condition
  unfold localFrame
  rw [Category.assoc, Category.assoc, h, ← Category.assoc (und e)]
  change P.frame.left ≫ ((lower e).iso.hom.left ≫ (tor (D.pull a Z)).X.hom) ≫ _ = _
  rw [Over.w, ← Category.assoc]
  exact (congrArg (fun k => k ≫ (D.L.map a).left) (Over.w P.frame)).trans (D.natural a).symm

lemma localFrame_comp (a : U ⟶ T) {P Q : D.Framed U} (Z : D.Under T)
    {d : D.forget P ⟶ D.forget Q} (hd : D.Preserves P Q d) (e : D.forget Q ⟶ D.pull a Z) :
    D.localFrame a P Z (d ≫ e) = D.localFrame a Q Z e := by
  have eq : P.frame.left ≫ und d = Q.frame.left := congrArg (fun k => k.left) hd
  unfold localFrame
  rw [und_comp, Category.assoc, ← Category.assoc P.frame.left, eq]

lemma localFrame_restrict (a : U ⟶ T) (P : D.Framed T) :
    D.localFrame a (D.restrict a P) (D.forget P) (𝟙 _) = a.left ≫ P.frame.left := by
  change (D.restrict a P).frame.left ≫ 𝟙 _ ≫ pr (D.L.map a) (D.forget P) = _
  rw [Category.id_comp, D.restrict_projection]

lemma preserves_of_localFrame (a : U ⟶ T) (P : D.Framed U) (Q : D.Framed T)
    (e : D.forget P ⟶ D.pull a (D.forget Q))
    (h : D.localFrame a P (D.forget Q) e = a.left ≫ Q.frame.left) :
    D.Preserves P (D.restrict a Q) e := by
  apply FramedTorsor.frame_ext D.G (D.L.map a) (P := Q.torsor)
  change (P.frame.left ≫ und e) ≫ pr (D.L.map a) (D.forget Q) =
    (D.restrict a Q).frame.left ≫ pr (D.L.map a) (D.forget Q)
  rw [Category.assoc, D.restrict_projection]
  exact h

lemma localFrame_map (a : U ⟶ T) (P Q : D.Framed T) (e : D.forget P ⟶ D.forget Q) :
    D.localFrame a (D.restrict a P) (D.forget Q) ((D.F.map a.op.toLoc).toFunctor.map e) =
      a.left ≫ P.frame.left ≫ und e := by
  unfold localFrame
  have w := rmap_pr (D.L.map a) e
  change (D.restrict a P).frame.left ≫ und (rmap (D.L.map a) e) ≫ _ = _
  rw [w, D.restrict_projection_assoc]

variable (g : V ⟶ U) (a : U ⟶ T) (r : V ⟶ T) (h : g ≫ a = r)

private lemma projection_comp (Z : D.Under T) :
    und (FppfTorsor.ArrowDescent.compare D.F g a r h Z) ≫ pr (D.L.map r) Z =
      pr (D.L.map g) (D.pull a Z) ≫ pr (D.L.map a) Z := by
  unfold FppfTorsor.ArrowDescent.compare F
  erw [mapComp'_reindex D.L _ g a r h]
  exact cmp_pr _ _ _ (by rw [← Functor.map_comp, h]) Z

/-- Projection and transport of a local frame commute with restriction. -/
lemma localFrame_natural (P : D.Framed U) (Z : D.Under T)
    (e : D.forget P ⟶ D.pull a Z) :
    D.localFrame r (D.restrict g P) Z ((D.F.map g.op.toLoc).toFunctor.map e ≫
      FppfTorsor.ArrowDescent.compare D.F g a r h Z) = g.left ≫ D.localFrame a P Z e := by
  unfold localFrame
  change (D.restrict g P).frame.left ≫ und (rmap (D.L.map g) e ≫
    FppfTorsor.ArrowDescent.compare D.F g a r h Z) ≫ _ = _
  rw [und_comp, Category.assoc, D.projection_comp g a r h, rmap_pr_assoc]
  exact D.restrict_projection_assoc g P (und e ≫ pr (D.L.map a) Z)

section
variable {ι : Type t} {X : ι → Over B} {f : ∀ i, X i ⟶ T}

/-- The component of a descent morphism with target written as a pullback. -/
def descentComponent (F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u+1,u+1})
    (M : F.DescentData f) (Z : F.obj (.mk (op T))) (e : M ⟶ (F.toDescentData f).obj Z) (i : ι) :
    M.obj i ⟶ (F.map (f i).op.toLoc).toFunctor.obj Z := e.hom i

/-- An overlap equation with both targets identified with the same pullback. -/
structure ComparisonSquare (F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u+1,u+1})
    {A C Y : Over B} (i : A ⟶ T) (j : C ⟶ T) (q : Y ⟶ T)
    (b : Y ⟶ A) (c : Y ⟶ C) (hb : b ≫ i = q) (hc : c ≫ j = q)
    (P : F.obj (.mk (op A))) (Q : F.obj (.mk (op C))) (Z : F.obj (.mk (op T)))
    (e : P ⟶ (F.map i.op.toLoc).toFunctor.obj Z) (e' : Q ⟶ (F.map j.op.toLoc).toFunctor.obj Z)
    (d : (F.map b.op.toLoc).toFunctor.obj P ⟶ (F.map c.op.toLoc).toFunctor.obj Q) : Prop where
  eq : (F.map b.op.toLoc).toFunctor.map e ≫ FppfTorsor.ArrowDescent.compare F b i q hb Z =
      d ≫ (F.map c.op.toLoc).toFunctor.map e' ≫ FppfTorsor.ArrowDescent.compare F c j q hc Z

private lemma comm_compare (F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u+1,u+1})
    (M : F.DescentData f) (Z : F.obj (.mk (op T))) (e : M ⟶ (F.toDescentData f).obj Z)
    {Y : Over B} (q : Y ⟶ T) {i j : ι} (b : Y ⟶ X i) (c : Y ⟶ X j)
    (hb : b ≫ f i = q) (hc : c ≫ f j = q) :
    ComparisonSquare F (f i) (f j) q b c hb hc (M.obj i) (M.obj j) Z
      (descentComponent F M Z e i) (descentComponent F M Z e j) (M.hom q b c hb hc) := by
  constructor
  unfold descentComponent
  rw [← Category.assoc (M.hom _ _ _ _ _), ← e.comm q b c hb hc]
  simp only [Pseudofunctor.toDescentData, Pseudofunctor.DescentData.ofObj_hom,
    FppfTorsor.ArrowDescent.compare, Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app,
    Category.comp_id]

/-- Compare the projections on an overlap when the two identifications
of the underlying torsors satisfy the descent equation. -/
lemma localFrame_overlap {A C Y : Over B} {i : A ⟶ T} {j : C ⟶ T} {q : Y ⟶ T}
    (b : Y ⟶ A) (c : Y ⟶ C) (hb : b ≫ i = q) (hc : c ≫ j = q)
    (P : D.Framed A) (Q : D.Framed C) (Z : D.Under T)
    (e : D.forget P ⟶ D.pull i Z) (e' : D.forget Q ⟶ D.pull j Z)
    (d : (D.F.map b.op.toLoc).toFunctor.obj (D.forget P) ⟶
      (D.F.map c.op.toLoc).toFunctor.obj (D.forget Q))
    (hd : D.Preserves (D.restrict b P) (D.restrict c Q) d)
    (w : ComparisonSquare D.F i j q b c hb hc (D.forget P) (D.forget Q) Z e e' d) :
    b.left ≫ D.localFrame i P Z e = c.left ≫ D.localFrame j Q Z e' := by
  rw [← D.localFrame_natural b i q hb, ← D.localFrame_natural c j q hc, w.eq]
  exact D.localFrame_comp q Z hd _

namespace Matching
variable {D : MarkedTests B S} (M : D.Matching f) (ht : D.Thin)
  (Z : D.Under T) (e : M.data ht ⟶ (D.F.toDescentData f).obj Z)

/-- One identification of a local object with a pullback of `Z`. -/
abbrev component (i : ι) : D.forget (M.obj i) ⟶ D.pull (f i) Z :=
  descentComponent D.F (M.data ht) Z e i

variable {Y : Over B} {i j : ι} (b : Y ⟶ X i) (c : Y ⟶ X j) (w : b ≫ f i = c ≫ f j)

include w in
/-- The projections of local frames agree on overlaps by the descent equation. -/
lemma compatible :
    b.left ≫ D.localFrame (f i) (M.obj i) Z (M.component ht Z e i) =
      c.left ≫ D.localFrame (f j) (M.obj j) Z (M.component ht Z e j) :=
  D.localFrame_overlap (i := f i) (j := f j) (q := c ≫ f j) b c w rfl (M.obj i) (M.obj j)
    Z (M.component ht Z e i) (M.component ht Z e j) ((M.data ht).hom (c ≫ f j) b c w rfl)
    (M.preserves_data ht (c ≫ f j) b c w rfl) (comm_compare D.F (M.data ht) Z e (c ≫ f j) b c w rfl)

end Matching
end
end Langlands.Ngo.Hitchin.MarkedTests
