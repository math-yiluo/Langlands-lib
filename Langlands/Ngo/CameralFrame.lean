import Langlands.Ngo.ToralTwistWeyl
import Langlands.Ngo.Endoscopy.Induction

/-! # Pairs of a frame and a lift to the split Cartan -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite
universe u v w z

namespace Langlands.Ngo.Cameral

variable {k : Type u} [Field k] {I : Type w} [Finite I] {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D E : Type v} [Group D] [Group E] {ρ : EtaleRightTorsor S D} {Q : EtaleRightTorsor S E}
  {a : D →* P.Aut} {θ : E →* D} (A : ToralTwist f ρ a)
  (δ : Q.ChangeOfGroup ρ θ) {T U V : Over S} (c : T ⟶ A.base.bundle)

/-- A point of the split Cartan above the parameter, in a frame of an
auxiliary torsor inducing the given outer frame. -/
structure Frame where
  s : Q.F.obj (op T)
  x : T ⟶ (Over.pullback f).obj (toralSpace k X)
  covers : A.base.chart (δ.map.app _ s) (x ≫ (Over.pullback f).map (toralCover k P)) = c

variable {A δ c}
namespace Frame

@[ext] theorem ext {p q : Frame A δ c} (hs : p.s = q.s) (hx : p.x = q.x) : p = q := by
  cases p
  cases q
  simp only at hs hx
  congr

/-- Restriction along a map of tests with compatible parameters. -/
def restrict (p : Frame A δ c) {b : U ⟶ A.base.bundle} (g : U ⟶ T) (h : g ≫ c = b) :
    Frame A δ b where
  s := Q.F.map g.op p.s
  x := g ≫ p.x
  covers := by
    rw [NatTrans.naturality_apply δ.map, Category.assoc, A.base.naturality, p.covers, h]

/-- Right translation by a Weyl element acts on the Cartan by its inverse. -/
def weyl (p : Frame A δ c) (w : P.weylGroup) : Frame A δ c where
  s := p.s
  x := p.x ≫ (Over.pullback f).map (toralSpaceTransport k P (w⁻¹).val).asIso.hom
  covers := by
    rw [Category.assoc, ← Functor.map_comp, toralSpaceTransport_cover,
      toralBaseTransport_weyl, Category.comp_id, p.covers]

/-- Rewriting the same point of the twisted Cartan in a translated frame. -/
def change (p : Frame A δ c) (d : E) : Frame A δ c where
  s := Q.act p.s (LocallyConstant.const T.left d)
  x := p.x ≫ (relativeSpaceAction f a (θ d)).asIso.inv
  covers := by
    rw [δ.map_act]
    change A.base.chart (ρ.act (δ.map.app _ p.s) (LocallyConstant.const T.left (θ d))) _ = c
    rw [A.base.changeFrame, Category.assoc, Category.assoc, ← relativeSpaceAction_cover,
      Iso.inv_hom_id_assoc, p.covers]

/-- Combined change of frame and lift, for the semidirect product convention
whose action on characters is `weylLift (a.comp θ)`. -/
def move (p : Frame A δ c) (q : P.weylGroup ⋊[weylAction (a.comp θ)] E) : Frame A δ c :=
  (p.weyl q.left).change q.right

theorem change_x (p : Frame A δ c) (d : E) :
    (p.change d).x = p.x ≫ (Over.pullback f).map
      (toralSpaceTransport k P (a (θ d))⁻¹).asIso.hom := by
  rw [map_inv (toralSpaceTransport k P)]
  rfl

theorem move_x (p : Frame A δ c) (q : P.weylGroup ⋊[weylAction (a.comp θ)] E) :
    (p.move q).x = p.x ≫ (Over.pullback f).map
      (toralSpaceTransport k P (weylLift (a.comp θ) q)⁻¹).asIso.hom := by
  unfold move
  rw [change_x, weylLift_apply, mul_inv_rev, map_mul]
  change (p.x ≫ (Over.pullback f).map (toralSpaceTransport k P q.left.val⁻¹).asIso.hom) ≫ _ = _
  rw [Category.assoc, ← Functor.map_comp]
  rfl

@[simp] theorem move_one (p : Frame A δ c) : p.move 1 = p := by
  apply ext
  · exact Q.act_one p.s
  · rw [move_x, map_one, inv_one, map_one]
    exact (congrArg (p.x ≫ ·) ((Over.pullback f).map_id _)).trans (Category.comp_id _)

theorem move_mul (p : Frame A δ c) (q r : P.weylGroup ⋊[weylAction (a.comp θ)] E) :
    (p.move q).move r = p.move (q * r) := by
  apply ext
  · exact Q.act_mul p.s (LocallyConstant.const _ q.right) (LocallyConstant.const _ r.right)
  · rw [move_x, move_x, move_x, map_mul, mul_inv_rev, map_mul, Category.assoc,
      ← Functor.map_comp]
    rfl

theorem restrict_move (p : Frame A δ c) {b : U ⟶ A.base.bundle} (g : U ⟶ T) (h : g ≫ c = b)
    (q : P.weylGroup ⋊[weylAction (a.comp θ)] E) :
    (p.move q).restrict g h = (p.restrict g h).move q := by
  apply ext
  · exact Q.restrict_act g p.s (LocallyConstant.const _ q.right)
  · change g ≫ (p.move q).x = _
    rw [move_x, move_x]
    exact (Category.assoc _ _ _).symm

/-- The associated lift in the twisted Cartan. -/
def lift (p : Frame A δ c) : T ⟶ A.space.bundle :=
  A.space.chart (δ.map.app _ p.s) p.x

@[reassoc (attr := simp)] theorem lift_cover (p : Frame A δ c) : p.lift ≫ A.cover = c :=
  (A.cover_chart _ _).trans p.covers

@[simp] theorem change_lift (p : Frame A δ c) (d : E) : (p.change d).lift = p.lift := by
  change A.space.chart (δ.map.app _ (Q.act p.s (LocallyConstant.const T.left d))) _ = _
  rw [δ.map_act]
  change A.space.chart (ρ.act (δ.map.app _ p.s) (LocallyConstant.const T.left (θ d)))
    (p.x ≫ (relativeSpaceAction f a (θ d)).asIso.inv) = _
  rw [A.space.changeFrame, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

@[simp] theorem restrict_lift (p : Frame A δ c) {b : U ⟶ A.base.bundle}
    (g : U ⟶ T) (h : g ≫ c = b) : (p.restrict g h).lift = g ≫ p.lift := by
  change A.space.chart (δ.map.app _ (Q.F.map g.op p.s)) (g ≫ p.x) = _
  rw [NatTrans.naturality_apply δ.map, A.space.naturality]
  rfl

end Frame
end Langlands.Ngo.Cameral
