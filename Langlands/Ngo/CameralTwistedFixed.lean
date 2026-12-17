import Langlands.Ngo.CameralFamily

/-! # A group scheme representing the twisted fixed functor -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite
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

/-- Restriction of tests regarded as schemes over the twisted quotient. -/
def overParameter {A : ToralTwist f ρ a} {c : T ⟶ A.base.bundle} {b : U ⟶ A.base.bundle}
    (g : U ⟶ T) (h : g ≫ c = b) : Over.mk b.left ⟶ Over.mk c.left :=
  Over.homMk g.left (congrArg Over.Hom.left h)

/-- Evaluation on the cameral cover in an outer frame, with the action on
characters determined by changing the frame and the lift together. -/
structure Evaluation (M : GroupScheme A.base.bundle.left) where
  eval {T : Over S} {c : T ⟶ A.base.bundle} : Frame A (.id ρ) c →
    ((Over.mk c.left ⟶ M.X) →* (Multiplicative X →* (Γ(T.left, ⊤))ˣ))
  naturality {T U : Over S} {c : T ⟶ A.base.bundle} {b : U ⟶ A.base.bundle}
    (g : U ⟶ T) (h : g ≫ c = b) (p : Frame A (.id ρ) c) (y : Over.mk c.left ⟶ M.X) (χ : X) :
    eval (p.restrict g h) (overParameter g h ≫ y) (Multiplicative.ofAdd χ) =
      Units.map g.left.appTop.hom.toMonoidHom (eval p y (Multiplicative.ofAdd χ))
  move {T : Over S} {c : T ⟶ A.base.bundle} (p : Frame A (.id ρ) c)
    (q : P.weylGroup ⋊[weylAction a] D) (y : Over.mk c.left ⟶ M.X) (χ : X) :
    eval (p.move q) y (Multiplicative.ofAdd χ) =
      eval p y (Multiplicative.ofAdd ((weylLift a q).weightEquiv χ))

variable {A} {M : GroupScheme A.base.bundle.left} (e : Evaluation A M)
  (δ : Q.ChangeOfGroup ρ θ) (c : T ⟶ A.base.bundle)

namespace Evaluation

/-- Evaluate a section after every change of test. -/
def family : (Over.mk c.left ⟶ M.X) →* families A (.id ρ) c where
  toFun y := ⟨fun _ g p => e.eval p (overParameter g rfl ≫ y), by
    constructor
    · intro U V g p h χ
      dsimp only
      rw [← e.naturality h (Category.assoc h g c).symm p]
      congr 2
    · intro U g p q χ
      exact e.move p q _ χ⟩
  map_one' := by
    apply Subtype.ext
    funext U g p
    exact (congrArg (e.eval p) (MonObj.comp_one _)).trans (map_one _)
  map_mul' y z := by
    apply Subtype.ext
    funext U g p
    exact (congrArg (e.eval p) (MonObj.comp_mul (overParameter g rfl) y z)).trans
      (map_mul (e.eval p) (overParameter g rfl ≫ y) (overParameter g rfl ≫ z))

/-- The same evaluation using any auxiliary torsor inducing the outer frame. -/
def inFrames : (Over.mk c.left ⟶ M.X) →* families A δ c :=
  (reframe δ c).comp (e.family c)

/-- Evaluation represents the fixed functor in all these frames. -/
def IsFixed : Prop :=
  ∀ {E : Type v} [Group E] {Q : EtaleRightTorsor S E} {θ : E →* D}
    (δ : Q.ChangeOfGroup ρ θ) {T : Over S} (c : T ⟶ A.base.bundle),
      Function.Bijective (e.inFrames δ c)

/-- Evaluation represents the subgroup defined by the root condition. -/
def IsRoot : Prop :=
  ∀ {E : Type v} [Group E] {Q : EtaleRightTorsor S E} {θ : E →* D}
    (δ : Q.ChangeOfGroup ρ θ) {T : Over S} (c : T ⟶ A.base.bundle),
      Function.Injective (e.inFrames δ c) ∧ (e.inFrames δ c).range = rootFamilies A δ c

end Evaluation

/-- The relative group of diagonal fixed points with evaluation on the cover. -/
structure TwistedFixed (A : ToralTwist f ρ a) where
  group : CommGroupScheme A.base.bundle.left
  affine : IsAffineHom group.X.hom
  smooth : Smooth group.X.hom
  evaluation : Evaluation A group.toGrp
  fixed : evaluation.IsFixed

end Cameral

/-- Representability of the fixed functor including the simultaneous
description in auxiliary frames of Lemma 2.4.4. -/
def CameralTwistedFixedStatement : Prop :=
  ∀ (k : Type u) [Field k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] (P : RootDatum I X Y) [P.IsReduced] (b : P.Base),
    GoodCharacteristic k b → ∀ {S : Scheme.{u}} (f : S ⟶ Spec (CommRingCat.of k))
      {D : Type v} [Group D] (ρ : EtaleRightTorsor S D) (a : D →* P.Aut) (A : ToralTwist f ρ a),
        Nonempty (Cameral.TwistedFixed A)

end Langlands.Ngo
