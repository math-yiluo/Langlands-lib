import Langlands.GroupScheme.Loop.SpringerAction
import Langlands.GroupScheme.TorsorChangeGroup

/-! # Transport of disc twists to framed loop torsors -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscLoop

variable {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}
  {J G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
  {H K : GroupScheme (discSpec A).left}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 600000

/-- Retain a disc torsor and its puncture point in the given group coordinates. -/
def framed (d : K ≅ discGroup G A) (P : FppfTorsor K) (p : Over.mk (puncture A).left ⟶ P.X) : Framed G A :=
  ⟨P.changeGroup d, p⟩

/-- Isomorphic torsors with matching points give the same Grassmannian class. -/
theorem framed_eq (d : K ≅ discGroup G A) {P Q : FppfTorsor K}
    {p : Over.mk (puncture A).left ⟶ P.X} {q : Over.mk (puncture A).left ⟶ Q.X} (v : P ⟶ Q) (hv : p ≫ v.iso.hom = q) :
    (Quotient.mk _ (framed d P p) : Grassmannian G A) = Quotient.mk _ (framed d Q q) :=
  Quotient.sound (show (framed d P p).Rel (framed d Q q) from ⟨v.changeGroup d, hv⟩)

variable (e : H ≅ discGroup J A) (d : K ≅ discGroup G A) (θ : J ⟶ G)
  {P : FppfTorsor K} [a : SchemeAction H P.X] (p : Over.mk (puncture A).left ⟶ P.X)

/-- The transported stabilizer action commutes with the structure group and
acts at the puncture frame by the inverse of the specified homomorphism. -/
structure FrameLaw (e : H ≅ discGroup J A) (d : K ≅ discGroup G A) (θ : J ⟶ G)
    {P : FppfTorsor K} [a : SchemeAction H P.X] (p : Over.mk (puncture A).left ⟶ P.X) : Prop where
  commute : ∀ {T : Over (discSpec A).left} (h : T ⟶ H.X) (g : T ⟶ K.X) (x : T ⟶ P.X),
    a.act h (g • x) = g • a.act h x
  frame : ∀ {T : Over (discSpec A).left} (h : T ⟶ (discGroup J A).X) (t : T ⟶ Over.mk (puncture A).left),
    a.act (h ≫ e.inv.hom.hom) (t ≫ p) =
      ((h ≫ ((baseChange (discSpec A).hom).map θ).hom.hom)⁻¹ ≫ d.inv.hom.hom) • (t ≫ p)

namespace FrameLaw

variable {e d θ p} (b : FrameLaw e d θ (P := P) p)

/-- The integral action obtained by changing coordinates on both groups. -/
def integral : Framed.IntegralAction θ (framed d P p) where
  action := a.restrict e.inv
  commute {T} h g x := by
    let y : T ⟶ P.X := x
    have u := P.changeGroup_smul d g x
    have v := P.changeGroup_smul d g ((a.restrict e.inv).act h y)
    refine (congrArg ((a.restrict e.inv).act h) u).trans ?_
    refine (SchemeAction.restrict_act a e.inv h _).trans ?_
    refine (b.commute (h ≫ e.inv.hom.hom) (g ≫ d.inv.hom.hom) y).trans ?_
    exact (congrArg (fun z : T ⟶ P.X => (g ≫ d.inv.hom.hom) • z)
      (SchemeAction.restrict_act a e.inv h y).symm).trans v.symm
  frame h t := by
    refine (SchemeAction.restrict_act a e.inv h (t ≫ p)).trans ((b.frame h t).trans ?_)
    exact (P.changeGroup_smul d _ (t ≫ p)).symm

variable {R : FppfTorsor H} (r : Over.mk (puncture A).left ⟶ R.X) (W : TwistedTorsor R P)

/-- The existing quotient over the disc is also the quotient for the
integral action, with exactly the same quotient morphism. -/
def twist : b.integral.Twist (framed e R r) := by
  letI := b.integral.action
  exact {
    Q := W.Q.changeGroup d
    q := W.q
    invariant {T} h x y := by
      refine Eq.trans ?_ (W.invariant (h ≫ e.inv.hom.hom) x y)
      exact congrArg₂ (fun z : T ⟶ R.X => fun u : T ⟶ P.X => lift z u ≫ W.q)
        (R.changeGroup_smul e h x) (SchemeAction.restrict_act a e.inv h y)
    isIso_pair := W.isIso_pair
    equivariant {T} g x y := by
      refine (congrArg (fun z : T ⟶ P.X => lift (show T ⟶ R.X from x) z ≫ W.q)
        (P.changeGroup_smul d g y)).trans ?_
      exact (W.equivariant (g ≫ d.inv.hom.hom) x y).trans
        (W.Q.changeGroup_smul d g (lift x y ≫ W.q)).symm }

variable [IsAffineHom J.X.hom] [IsAffineHom G.X.hom] [Flat J.X.hom]
  (ht : TwistedTorsorStatement.{u}) {X : Set (Grassmannian G A)} (hs : Loop.Picard.Stable θ X)

include b in
/-- To identify the action on classes it suffices to identify the resulting
framed torsor with the quotient, checking its point on the puncture. -/
theorem act_val (z : X) (hz : z.val = Quotient.mk _ (framed d P p))
    {Q : FppfTorsor K} (q : Over.mk (puncture A).left ⟶ Q.X) (v : Q ⟶ W.Q)
    (hv : q ≫ v.iso.hom = lift r p ≫ W.q) :
    (Loop.Picard.act ht hs (Quotient.mk _ (framed e R r)) z).val =
      Quotient.mk _ (framed d Q q) := by
  rw [Loop.Picard.act_val ht hs (framed e R r) (framed d P p) z hz b.integral (b.twist r W)]
  exact (framed_eq d v hv).symm

/-- Compute the class with independently chosen representatives of both inputs. -/
theorem act_val_of_maps {R' : FppfTorsor H} {P' Q : FppfTorsor K}
    (r' : Over.mk (puncture A).left ⟶ R'.X) (p' : Over.mk (puncture A).left ⟶ P'.X)
    (q : Over.mk (puncture A).left ⟶ Q.X) (l : R' ⟶ R) (m : P' ⟶ P) (v : Q ⟶ W.Q)
    (b' : FrameLaw e d θ (P := P) (p' ≫ m.iso.hom))
    (hv : q ≫ v.iso.hom = lift (r' ≫ l.iso.hom) (p' ≫ m.iso.hom) ≫ W.q)
    (z : X) (hz : z.val = Quotient.mk _ (framed d P' p')) :
    (Loop.Picard.act ht hs (Quotient.mk _ (framed e R' r')) z).val =
      Quotient.mk _ (framed d Q q) := by
  rw [framed_eq e (p := r') l rfl]
  exact b'.act_val (r' ≫ l.iso.hom) W ht hs z (hz.trans (framed_eq d m rfl)) q v hv

variable {D : SpringerDatum G} [IsSeparated D.V.hom] (hf : D.Fixes θ)

/-- The descended Springer section on any output representative identified
with the quotient by a point-preserving isomorphism. -/
def twistSection (s : D.Sections (framed d P p))
    {Q : FppfTorsor K} (q : Over.mk (puncture A).left ⟶ Q.X) (v : Q ⟶ W.Q)
    (hv : q ≫ v.iso.hom = lift r p ≫ W.q) : D.Sections (framed d Q q) :=
  (s.twist b.integral hf (framed e R r) (b.twist r W)).transport (v.changeGroup d) hv

end FrameLaw
end Langlands.Ngo.Hitchin.DiscLoop
