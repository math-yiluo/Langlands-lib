import Langlands.Ngo.ToralTwistTorsor
import Langlands.GroupScheme.Torus.Relative

/-! # The cameral torus over a regular parameter -/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

universe u v w z

variable {D : Type v} [Group D] {S B : Scheme.{u}} {ρ : EtaleRightTorsor S D}
  {R : Type u} [CommRing R] {X : Type u} [AddCommGroup X] {I : Type w} {Y : Type z}
  [AddCommGroup Y] {P : RootDatum I X Y} {f : S ⟶ Spec (CommRingCat.of R)}
  {a : D →* P.Aut} [Finite I] {A : ToralTwist f ρ a}

attribute [local instance] finite_weylGroup

namespace ToralTwist

variable {r : B ⟶ S} {T U : Over B} (W : A.Weyl) (c : Over.mk r ⟶ A.base.bundle)

/-- The parameter induced on a test scheme over `B`. -/
def parameter (T : Over B) : (Over.map r).obj T ⟶ A.base.bundle :=
  (Over.homMk T.hom rfl : (Over.map r).obj T ⟶ Over.mk r) ≫ c

/-- A cameral lift of the parameter over a test scheme. -/
abbrev LiftOver (T : Over B) := A.Lifts (parameter c T)

variable {c}

def restrictLift (m : U ⟶ T) (x : LiftOver c T) : LiftOver c U :=
  ⟨(Over.map r).map m ≫ x.val, by
    rw [Category.assoc, x.property, parameter, parameter, ← Category.assoc]
    exact congrArg (· ≫ c) (Over.OverMorphism.ext (Over.w m))⟩

/-- Change the lift by the inverse Weyl label in the original frame. -/
def Weyl.moveLift (s : ρ.F.obj (op ((Over.map r).obj T))) (x : LiftOver c T)
    (q : P.weylGroup ⋊[weylAction a] D) : LiftOver c T :=
  ⟨W.action.act (W.chart s (ConstantFinite.point _ q.left⁻¹)) x.val,
    (W.point_cover s _ x.val).trans x.property⟩

variable (c)

/-- A realization of the twist of the torus by the cameral cover. Its evaluation
charts identify points with homomorphisms from the character lattice to units.
The transition is specified for the right action on pairs of a frame and a lift. -/
structure CameralTorus where
  group : CommGroupScheme B
  torus : RelativeTorus.IsTorus group.toGrp
  eval {T : Over B} : ρ.F.obj (op ((Over.map r).obj T)) → LiftOver c T →
    ((T ⟶ group.X) ≃* (Multiplicative X →* (Γ(T.left, ⊤))ˣ))
  naturality {U T : Over B} (m : U ⟶ T) (s : ρ.F.obj (op ((Over.map r).obj T)))
      (x : LiftOver c T) (y : T ⟶ group.X) (χ : X) :
    eval (ρ.F.map ((Over.map r).map m).op s) (restrictLift m x) (m ≫ y)
        (Multiplicative.ofAdd χ) =
      Units.map m.left.appTop.hom.toMonoidHom (eval s x y (Multiplicative.ofAdd χ))
  change {T : Over B} (s : ρ.F.obj (op ((Over.map r).obj T))) (x : LiftOver c T)
      (q : P.weylGroup ⋊[weylAction a] D) (y : T ⟶ group.X) (χ : X) :
    eval (ρ.act s (LocallyConstant.const T.left q.right)) (W.moveLift s x q) y
        (Multiplicative.ofAdd χ) =
      eval s x y (Multiplicative.ofAdd ((weylLift a q).weightEquiv χ))

namespace CameralTorus

variable {W c} (J K : CameralTorus W c)

/-- Local comparison of two realizations using the same frame and lift. -/
def compare (s : ρ.F.obj (op ((Over.map r).obj T))) (x : LiftOver c T) :
    (T ⟶ J.group.X) ≃* (T ⟶ K.group.X) :=
  (J.eval s x).trans (K.eval s x).symm

@[simp] theorem eval_compare (s : ρ.F.obj (op ((Over.map r).obj T))) (x : LiftOver c T)
    (y : T ⟶ J.group.X) : K.eval s x (J.compare K s x y) = J.eval s x y :=
  MulEquiv.apply_symm_apply _ _

/-- The comparison is independent of simultaneous translation by a constant label. -/
theorem compare_change (s : ρ.F.obj (op ((Over.map r).obj T))) (x : LiftOver c T)
    (q : P.weylGroup ⋊[weylAction a] D) :
    J.compare K (ρ.act s (LocallyConstant.const T.left q.right)) (W.moveLift s x q) =
      J.compare K s x := by
  apply MulEquiv.ext
  intro y
  apply (K.eval (ρ.act s (LocallyConstant.const T.left q.right)) (W.moveLift s x q)).injective
  apply MonoidHom.ext
  intro l
  rw [show l = Multiplicative.ofAdd l.toAdd from rfl]
  rw [eval_compare, J.change, K.change, eval_compare]

/-- The comparison commutes with further restriction to any test. -/
theorem compare_naturality (m : U ⟶ T) (s : ρ.F.obj (op ((Over.map r).obj T)))
    (x : LiftOver c T) (y : T ⟶ J.group.X) :
    J.compare K (ρ.F.map ((Over.map r).map m).op s) (restrictLift m x) (m ≫ y) =
      m ≫ J.compare K s x y := by
  apply (K.eval (ρ.F.map ((Over.map r).map m).op s) (restrictLift m x)).injective
  apply MonoidHom.ext
  intro l
  rw [show l = Multiplicative.ofAdd l.toAdd from rfl]
  rw [eval_compare, J.naturality, K.naturality, eval_compare]

end CameralTorus
end ToralTwist

/-- Existence of the torus associated to a regular parameter by the cameral cover. -/
def CameralTorusStatement : Prop :=
  ∀ (k : Type u) [Field k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] (P : RootDatum I X Y) [P.IsReduced] (b : P.Base),
    GoodCharacteristic k b → ∀ {S : Scheme.{u}} (f : S ⟶ Spec (CommRingCat.of k))
      {D : Type v} [Group D] (ρ : EtaleRightTorsor S D) (a : D →* P.Aut) (A : ToralTwist f ρ a)
      (W : A.Weyl) {B : Scheme.{u}} (r : B ⟶ S) (c : Over.mk r ⟶ A.base.bundle),
      c.left ⁻¹ᵁ A.regular = ⊤ → Nonempty (ToralTwist.CameralTorus W c)

end Langlands.Ngo
