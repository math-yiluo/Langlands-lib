import Langlands.Ngo.CameralRegularEvaluation
import Langlands.Ngo.ToralTwistDilation
import Langlands.Ngo.Hitchin.DilationOfGm
import Langlands.Ngo.Hitchin.LineTwistGroup

/-! # Scalar invariance of regular cameral evaluation -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme.ActionStabilizer Langlands.Ngo.Hitchin
universe u v w z

namespace Langlands.Ngo

/-- Simultaneous dilation of the toral lift and the group point preserves
regular cameral evaluation in an unchanged outer frame. -/
def CameralDilationStatement : Prop :=
  ∀ {k : Type u} [Field k] {I : Type w} [Finite I] {X : Type u} {Y : Type z}
    [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
    {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
    {ρ : EtaleRightTorsor S D} {a : D →* P.Aut} {A : ToralTwist f ρ a}
    {J : GroupScheme A.base.bundle.left} (u : Cameral.Evaluation A J), u.Regular →
  ∀ {d : ToralDilation k P} (E : A.Dilation d)
    (σ : Dilation ((Over.map A.base.bundle.hom).obj J.X)),
    GroupDilation J (.ofGm E.baseAction) σ →
  ∀ {T : Over S} {c : T ⟶ A.base.bundle}, c.left ⁻¹ᵁ A.regular = ⊤ →
  ∀ (p : Cameral.Frame A (.id ρ) c) (r : Γ(T.left, ⊤)ˣ)
    (p' : Cameral.Frame A (.id ρ) ((Dilation.ofGm E.baseAction).act r c))
    (y : Over.mk c.left ⟶ J.X)
    (y' : Over.mk ((Dilation.ofGm E.baseAction).act r c).left ⟶ J.X),
    p'.lift = (Dilation.ofGm E.spaceAction).act r p.lift → p'.s = p.s →
    y'.left = (σ.act r (totalPoint (J := J) c y)).left → u.eval p' y' = u.eval p y

end Langlands.Ngo
