import Langlands.Ngo.Hitchin.ParameterStack
import Langlands.GroupScheme.TorsorClassifyingPrestack

/-! # Pullback comparisons for descent with a marked section -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor.ArrowDescent
open Langlands.CategoryTheory.StackPullback

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

/-- A family of tests for a group scheme with compatible marks from the parameter tests. -/
structure MarkedTests (B S : Scheme.{u}) where
  G : GroupScheme S
  L : Over B ⥤ Over S
  m (T : Over B) : T.left ⟶ (L.obj T).left
  natural {U T : Over B} (f : U ⟶ T) : f.left ≫ m T = m U ≫ (L.map f).left

namespace MarkedTests

variable {B S : Scheme.{u}} (D : MarkedTests B S) {T U V W : Over B}

/-- Underlying pseudofunctor of torsors. -/
abbrev F := reindex D.L (FppfTorsor.classifying D.G)

abbrev Framed (T : Over B) := FramedTorsor.Fiber D.G (D.L.obj T) (Over.mk (D.m T))

abbrev forget (P : D.Framed T) : D.F.obj (.mk (op T)) :=
  ULiftHom.objUp.{u+1,u+1} (C := FppfTorsor.Fiber D.G (D.L.obj T)) P.torsor

abbrev restrict (a : U ⟶ T) (P : D.Framed T) : D.Framed U :=
  FramedTorsor.restrictObj D.G (A := Over.mk (D.m U)) (B := Over.mk (D.m T))
    (D.L.map a) a.left (D.natural a) P

@[reassoc]
lemma restrict_projection (a : U ⟶ T) (P : D.Framed T) :
    (D.restrict a P).frame.left ≫ pr (D.L.map a) (D.forget P) = a.left ≫ P.frame.left :=
  FramedTorsor.restrictObj_projection D.G (A := Over.mk (D.m U)) (B := Over.mk (D.m T))
    (D.L.map a) a.left (D.natural a) P

/-- Condition on an arrow of the underlying pseudofunctor to respect the two frames. -/
def Preserves (P Q : D.Framed T) (e : D.forget P ⟶ D.forget Q) : Prop :=
  P.frame ≫ (lower e).iso.hom = Q.frame

lemma preserves_id (P : D.Framed T) : D.Preserves P P (𝟙 _) := Category.comp_id _

lemma preserves_comp {P Q R : D.Framed T} {e : D.forget P ⟶ D.forget Q}
    {d : D.forget Q ⟶ D.forget R} (h : D.Preserves P Q e) (k : D.Preserves Q R d) :
    D.Preserves P R (e ≫ d) := by
  change P.frame ≫ (lower e).iso.hom ≫ (lower d).iso.hom = R.frame
  rw [← Category.assoc, show P.frame ≫ _ = Q.frame from h]
  exact k

lemma preserves_inv {P Q : D.Framed T} {e : D.forget P ⟶ D.forget Q}
    {d : D.forget Q ⟶ D.forget P} (h : D.Preserves P Q e) (k : e ≫ d = 𝟙 _) :
    D.Preserves Q P d := by
  unfold Preserves at *
  rw [← h, Category.assoc]
  change P.frame ≫ (lower (e ≫ d)).iso.hom = _
  rw [k]
  exact Category.comp_id _

lemma preserves_map (g : U ⟶ T) {P Q : D.Framed T} {e : D.forget P ⟶ D.forget Q}
    (h : D.Preserves P Q e) :
    D.Preserves (D.restrict g P) (D.restrict g Q) ((D.F.map g.op.toLoc).toFunctor.map e) :=
  ((FramedTorsor.restrict D.G (A := Over.mk (D.m U)) (B := Over.mk (D.m T))
    (D.L.map g) g.left (D.natural g)).map
    (show P ⟶ Q from ⟨lower e, h⟩)).comm

variable (g : V ⟶ U) (a : U ⟶ T) (r : V ⟶ T) (h : g ≫ a = r)

lemma compare_projection (P : D.Framed T) :
    und (FppfTorsor.ArrowDescent.compare D.F g a r h (D.forget P)) ≫ pr (D.L.map r) (D.forget P) =
      pr (D.L.map g) (D.forget (D.restrict a P)) ≫ pr (D.L.map a) (D.forget P) := by
  unfold FppfTorsor.ArrowDescent.compare F
  erw [mapComp'_reindex D.L _ g a r h]
  exact cmp_pr _ _ _ (by rw [← Functor.map_comp, h]) (D.forget P)

/-- The comparison from iterated to direct restriction carries the iterated frame
onto the direct frame. -/
lemma preserves_compare (P : D.Framed T) :
    D.Preserves (D.restrict g (D.restrict a P)) (D.restrict r P)
      (FppfTorsor.ArrowDescent.compare D.F g a r h (D.forget P)) := by
  apply FramedTorsor.frame_ext D.G (D.L.map r) (P := P.torsor)
  change ((D.restrict g (D.restrict a P)).frame.left ≫
    und (FppfTorsor.ArrowDescent.compare D.F g a r h (D.forget P))) ≫ pr (D.L.map r) (D.forget P) =
      (D.restrict r P).frame.left ≫ pr (D.L.map r) (D.forget P)
  rw [Category.assoc, D.compare_projection g a r h, D.restrict_projection_assoc,
    D.restrict_projection, D.restrict_projection, ← Category.assoc, ← Over.comp_left, h]

lemma preserves_compare_symm (P : D.Framed T) :
    D.Preserves (D.restrict r P) (D.restrict g (D.restrict a P))
      ((D.F.mapComp' a.op.toLoc g.op.toLoc r.op.toLoc (by subst r; rfl)).hom.toNatTrans.app
        (D.forget P)) := by
  apply D.preserves_inv (D.preserves_compare g a r h P)
  exact Cat.Hom.inv_hom_id_toNatTrans_app _ _

/-- Frame preservation is stable under further restriction to an overlap. -/
lemma preserves_pullHom {b : U ⟶ W} {P : D.Framed T} {Q : D.Framed W}
    {e : D.forget (D.restrict a P) ⟶ D.forget (D.restrict b Q)}
    (he : D.Preserves (D.restrict a P) (D.restrict b Q) e)
    (s : V ⟶ W) (k : g ≫ b = s) :
    D.Preserves (D.restrict r P) (D.restrict s Q)
      (@pullHom _ _ D.F T W (D.forget P) (D.forget Q) U a b e V g r s h k) := by
  have ha := D.preserves_compare_symm g a r h P
  have hb := D.preserves_compare g b s k Q
  have hc := D.preserves_map g he
  have hd := D.preserves_comp (P := D.restrict g (D.restrict a P))
    (Q := D.restrict g (D.restrict b Q)) (R := D.restrict s Q) hc hb
  have ht := D.preserves_comp (P := D.restrict r P)
    (Q := D.restrict g (D.restrict a P)) (R := D.restrict s Q) ha hd
  exact ht

end MarkedTests
end Langlands.Ngo.Hitchin
