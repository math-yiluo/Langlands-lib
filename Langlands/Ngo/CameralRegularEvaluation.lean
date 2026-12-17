import Langlands.Ngo.CameralTwistedFixed

/-! # Evaluation of cameral groups over regular parameters -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.Ngo.ToralTwist
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo
namespace Cameral

variable {k : Type u} [Field k] {I : Type w} [Finite I] {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D E : Type v} [Group D] [Group E] {ρ : EtaleRightTorsor S D} {Q : EtaleRightTorsor S E}
  {a : D →* P.Aut} {θ : E →* D} (A : ToralTwist f ρ a)
  {T U V : Over S}
  {B : Scheme.{u}} {r : B ⟶ S}

attribute [local instance] finite_weylGroup

variable {A} {c : T ⟶ A.base.bundle} {δ : Q.ChangeOfGroup ρ θ}

namespace Frame

/-- Express a twisted lift in the given outer frame. -/
def ofLift (s : ρ.F.obj (op T)) (x : A.Lifts c) : Frame A (.id ρ) c where
  s := s
  x := (A.space.chart s).symm x.val
  covers := by
    change A.base.chart s _ = _
    rw [← A.cover_chart, Equiv.apply_symm_apply, x.property]

@[simp] theorem ofLift_lift (s : ρ.F.obj (op T)) (x : A.Lifts c) :
    (ofLift s x).lift = x.val := (A.space.chart s).apply_symm_apply _

theorem ext_lift {p q : Frame A δ c} (hs : p.s = q.s) (hx : p.lift = q.lift) : p = q := by
  apply ext hs
  apply (A.space.chart (δ.map.app _ q.s)).injective
  unfold lift at hx
  rwa [hs] at hx

@[simp] theorem ofLift_eta (p : Frame A (.id ρ) c) :
    ofLift p.s (⟨p.lift, p.lift_cover⟩ : A.Lifts c) = p :=
  ext_lift rfl (ofLift_lift _ _)

/-- In the twisted Cartan the frame change disappears, leaving just the
inverse Weyl translation in the original chart. -/
theorem move_lift (p : Frame A δ c) (W : A.Weyl) (q : P.weylGroup ⋊[weylAction (a.comp θ)] E) :
    (p.move q).lift = W.action.act
      (W.chart (δ.map.app _ p.s) (ConstantFinite.point T q.left⁻¹)) p.lift := by
  rw [move, change_lift, lift, lift, W.action_chart]
  rfl

variable {b : Over.mk r ⟶ A.base.bundle} {Z : Over B}

theorem ofLift_move (W : A.Weyl) (s : ρ.F.obj (op ((Over.map r).obj Z))) (x : LiftOver b Z)
    (q : P.weylGroup ⋊[weylAction a] D) :
    ofLift (ρ.act s (LocallyConstant.const Z.left q.right)) (W.moveLift s x q) =
      (ofLift s x).move q := by
  apply ext_lift
  · rfl
  rw [ofLift_lift, move_lift _ W, ofLift_lift]
  rfl

theorem ofLift_restrict {Z' : Over B} (m : Z' ⟶ Z)
    (s : ρ.F.obj (op ((Over.map r).obj Z))) (x : LiftOver b Z)
    (h : (Over.map r).map m ≫ parameter b Z = parameter b Z') :
    ofLift (ρ.F.map ((Over.map r).map m).op s) (restrictLift m x) =
      (ofLift s x).restrict ((Over.map r).map m) h := by
  apply ext_lift
  · rfl
  rw [ofLift_lift, restrict_lift, ofLift_lift]
  rfl

end Frame

variable (b : Over.mk r ⟶ A.base.bundle) {W : A.Weyl}
  {M : GroupScheme A.base.bundle.left} (e : Evaluation A M)

/-- In every chart the isomorphism must give the prescribed evaluation. -/
def Evaluation.MatchesTorus (L : CameralTorus W b)
    (d : (baseChange b.left).obj M ≅ L.group.toGrp) : Prop :=
  ∀ (Z : Over B) (s : ρ.F.obj (op ((Over.map r).obj Z))) (x : LiftOver b Z)
    (y : Z ⟶ ((baseChange b.left).obj M).X),
    L.eval s x (y ≫ d.hom.hom.hom) =
      e.eval (Frame.ofLift s x) (baseChangePointsEquiv b.left M Z y)

/-- Pointwise and scheme comparisons required of an evaluation over the
regular locus. -/
def Evaluation.Regular : Prop :=
  (∀ (T : Over S) (c : T ⟶ A.base.bundle), c.left ⁻¹ᵁ A.regular = ⊤ →
    ∀ p : Frame A (.id ρ) c, Function.Bijective (e.eval p)) ∧
  ∀ (W : A.Weyl) {B : Scheme.{u}} (r : B ⟶ S) (c : Over.mk r ⟶ A.base.bundle),
    c.left ⁻¹ᵁ A.regular = ⊤ → ∀ L : CameralTorus W c,
      ∃! d : (baseChange c.left).obj M ≅ L.group.toGrp, e.MatchesTorus c L d

end Cameral

/-- The fixed and root realizations both give the cameral torus over every
regular parameter, with all frame evaluations prescribed. -/
def CameralRegularEvaluationStatement : Prop :=
  ∀ (k : Type u) [Field k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] (P : RootDatum I X Y) [P.IsReduced] (b : P.Base),
    GoodCharacteristic k b → ∀ {S : Scheme.{u}} (f : S ⟶ Spec (CommRingCat.of k))
      {D : Type v} [Group D] (ρ : EtaleRightTorsor S D) (a : D →* P.Aut) (A : ToralTwist f ρ a)
      (M : GroupScheme A.base.bundle.left) (e : Cameral.Evaluation A M),
      e.IsFixed ∨ e.IsRoot → e.Regular

end Langlands.Ngo
