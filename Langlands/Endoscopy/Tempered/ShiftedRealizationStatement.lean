import Langlands.Endoscopy.Classification.GenericRealization
import Langlands.Endoscopy.Classification.LeviSignedTrace

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable GenericIntertwining

universe u v w i g r o a

/-- Change the lift in the generic realization by a residual involution.
The shifted extension pairs with the new normalized operator to give the
original self-intertwiner, transported by the identity on functions. -/
def ShiftedRealizationStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (z : p.Word)
    (ε₀ : (B.group p.residual).X), ε₀ ^ 2 = 1 →
    ∀ (c : p.Class) [NonarchimedeanGroup (B.group x).X] (Z : R.GenericRealization p c)
      (u : Lift Z.model.D Z.model.D),
    u.rep = (Z.model.levi (1, ε₀) : (B.group x).X) * (Z.lift z.toWeyl).rep →
    let π := R.linear.inducing p c
    let τ := Z.model.rep π
    let T := Z.model.toD (Z.model.rep_levi π)
    ∃ A : (u.act τ).Equiv τ, A.toLinearMap = R.shifted p z.toWeyl z.s₀ ε₀ c ∧
      ∀ f, u.selfMap τ (u.normalizedOperator τ (Z.family τ) (Z.scalar z.toWeyl)) A (T f) =
        T (R.selfMap p z c f)

end Langlands.Endoscopy.Tempered
