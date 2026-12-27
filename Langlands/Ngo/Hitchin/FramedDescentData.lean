import Langlands.Ngo.Hitchin.FramedDescentMaps

/-! # Descent data from matching framed torsors -/

noncomputable section
universe u t

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open Langlands.GroupScheme.FppfTorsor.ArrowDescent

namespace Langlands.Ngo.Hitchin.MarkedTests

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

variable {B S : Scheme.{u}} (D : MarkedTests B S) {T U : Over B}

/-- At most one framed arrow between any two framed torsors, on every test. -/
def Thin : Prop := ∀ (T : Over B) (P Q : D.Framed T), Subsingleton (P ⟶ Q)

abbrev lift {P Q : D.Framed T} (e : P ⟶ Q) : D.forget P ⟶ D.forget Q :=
  ULift.up e.torsorMap

lemma preserves_lift {P Q : D.Framed T} (e : P ⟶ Q) :
    D.Preserves P Q (D.lift e) := e.comm

lemma unique (h : D.Thin) {P Q : D.Framed T} {e d : D.forget P ⟶ D.forget Q}
    (he : D.Preserves P Q e) (hd : D.Preserves P Q d) : e = d := by
  have w := (h T P Q).elim (show P ⟶ Q from ⟨lower e, he⟩) ⟨lower d, hd⟩
  exact congrArg (fun k : P ⟶ Q => D.lift k) w

variable {ι : Type t} {X : ι → Over B} (f : ∀ i, X i ⟶ T)

/-- Local framed objects whose classes agree after any two restrictions
with the same composite to the parameter test. -/
structure Matching where
  obj (i : ι) : D.Framed (X i)
  related {Y : Over B} {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) (h : a ≫ f i = b ≫ f j) :
    Nonempty (D.restrict a (obj i) ⟶ D.restrict b (obj j))

namespace Matching
variable {D f} (M : D.Matching f)

/-- Choose an arrow over each overlap. -/
def transition {Y : Over B} {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j)
    (w : a ≫ f i = b ≫ f j) : D.restrict a (M.obj i) ⟶ D.restrict b (M.obj j) :=
  (M.related a b w).some

/-- Thinness gives all the descent equations for the chosen arrows. -/
def data (h : D.Thin) : D.F.DescentData f where
  obj i := D.forget (M.obj i)
  hom _ _ _ _ a b ha hb := D.lift (M.transition a b (ha.trans hb.symm))
  pullHom_hom Y' Y g q q' hq i j a b ha hb r s hr hs := by
    have he := D.preserves_lift (M.transition a b (ha.trans hb.symm))
    have hp := D.preserves_pullHom g a r hr (b := b) (P := M.obj i) (Q := M.obj j) he s hs
    have hd := D.preserves_lift (M.transition r s (by rw [← hr, ← hs, Category.assoc,
      Category.assoc, ha, hb]))
    exact D.unique h hp hd
  hom_self Y q i a ha := by
    exact D.unique h (D.preserves_lift (M.transition a a rfl)) (D.preserves_id _)
  hom_comp Y q i j k a b c ha hb hc := by
    have he := D.preserves_lift (M.transition a b (ha.trans hb.symm))
    have hd := D.preserves_lift (M.transition b c (hb.trans hc.symm))
    have ht := D.preserves_lift (M.transition a c (ha.trans hc.symm))
    exact D.unique h (D.preserves_comp he hd) ht

lemma preserves_data (h : D.Thin) {Y : Over B} (q : Y ⟶ T) {i j : ι}
    (a : Y ⟶ X i) (b : Y ⟶ X j) (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    D.Preserves (D.restrict a (M.obj i)) (D.restrict b (M.obj j))
      ((M.data h).hom q a b ha hb) :=
  D.preserves_lift (M.transition a b (ha.trans hb.symm))

end Matching

attribute [local irreducible] Langlands.GroupScheme.FppfTorsor.reindex

set_option maxHeartbeats 1800000 in
/-- The canonical descent datum of an underlying torsor respects the
restricted frames. -/
lemma preserves_canonical (P : D.Framed T) {Y : Over B} (q : Y ⟶ T) {i j : ι}
    (a : Y ⟶ X i) (b : Y ⟶ X j) (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    D.Preserves (D.restrict a (D.restrict (f i) P)) (D.restrict b (D.restrict (f j) P))
      (((D.F.toDescentData f).obj (D.forget P)).hom q a b ha hb) := by
  have he := D.preserves_compare a (f i) q ha P
  have hd := D.preserves_compare_symm b (f j) q hb P
  have ht := D.preserves_comp (P := D.restrict a (D.restrict (f i) P))
    (Q := D.restrict q P) (R := D.restrict b (D.restrict (f j) P)) he hd
  exact ht

set_option maxHeartbeats 2900000 in
/-- Local framed arrows between restrictions of two global objects
automatically commute with their canonical descent data. -/
def descentMap (h : D.Thin) (P Q : D.Framed T)
    (e : ∀ i, D.restrict (f i) P ⟶ D.restrict (f i) Q) :
    (D.F.toDescentData f).obj (D.forget P) ⟶ (D.F.toDescentData f).obj (D.forget Q) where
  hom i := D.lift (e i)
  comm Y q i j a b ha hb := by
    have hi := D.preserves_map a (D.preserves_lift (e i))
    have hj := D.preserves_map b (D.preserves_lift (e j))
    have hp := D.preserves_canonical f P q a b ha hb
    have hq := D.preserves_canonical f Q q a b ha hb
    have hl := D.preserves_comp hi hq
    have hr := D.preserves_comp hp hj
    have ht := D.unique h hl hr
    exact ht

/-- Fullness descends the local arrows to an underlying arrow whose
restrictions all respect frames. -/
lemma exists_map (h : D.Thin) [(D.F.toDescentData f).Full] (P Q : D.Framed T)
    (e : ∀ i, Nonempty (D.restrict (f i) P ⟶ D.restrict (f i) Q)) :
    ∃ d : D.forget P ⟶ D.forget Q, ∀ i,
      D.Preserves (D.restrict (f i) P) (D.restrict (f i) Q)
        ((D.F.map (f i).op.toLoc).toFunctor.map d) := by
  let k := D.descentMap f h P Q (fun i => (e i).some)
  obtain ⟨d, hd⟩ := (D.F.toDescentData f).map_surjective k
  refine ⟨d, fun i => ?_⟩
  change D.Preserves (D.restrict (f i) P) (D.restrict (f i) Q)
    (((D.F.toDescentData f).map d).hom i)
  rw [hd]
  exact D.preserves_lift (e i).some

end Langlands.Ngo.Hitchin.MarkedTests
