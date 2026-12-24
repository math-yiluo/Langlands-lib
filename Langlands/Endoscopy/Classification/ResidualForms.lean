import Langlands.Endoscopy.Classification.PadicLate
import Langlands.Endoscopy.Classification.ResidualSplitting

/-! # Unitary induction before the residual splitting -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Weil.Local ECR.Parabolic
universe u v w i h o a l
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

namespace PacketTable.Transfers.Operators
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,u,max u h,o} K}
    {D : B.Transfers.{u,v,w,i,u,max u h,o,a}} (R : D.Operators)

/-- The non-self-dual calculation uses the trace on each smaller class.
No splitting or semisimplicity assumption is imposed. -/
def ResidualInductionFormula (x : Key K) : Prop :=
  ∀ (q : B.ProperInduction x), q.t = 1 →
    ¬ (∀ j, B.C.dualConj (q.gl j) = q.gl j) →
    B.HasDetAction q.residual ∧ B.HasDetAction x ∧
    ∃ (P : ParabolicModel (B.group x).X (q.Levi R.linear))
      (A : GeneralLinearData.{u,v,w,l} B.C q.glBlocks) (I : q.MatrixOfClasses)
      (J : Induction A B.S (B.P q.residual) (B.P x) I),
      P.Normalized (B.group x) ∧ q.InductionTrace R.linear P J ∧ q.TransferTests D J

end PacketTable.Transfers.Operators

/-- Positivity for the individual normalized inductions and the residual
criterion it supplies, followed by its application to a proper key. -/
def ResidualFormsStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p),
    let W := localWeilGroup F
    ∀ (L : LocalSystem.{u,v,w,i,u,max u h,o,a} W) (C : Comparisons W)
      (G : Index (Quadratic W)), (L.componentClaims C).Below G → L.TowerStrings F G.extension →
      ∀ ψ, let B := L.table G.extension
           let R := L.ops G.extension
           let x := G.key ψ
           (∀ (q : B.ProperInduction x) (P : ParabolicModel (B.group x).X (q.Levi R.linear)),
             P.Normalized (B.group x) → ∀ c : q.Class, IsUnitarizable (q.ind R.linear P c)) ∧
           (R.ResidualInductionFormula.{u,v,w,i,h,o,a,l} x →
             R.ResidualTransfer.{u,v,w,i,u,max u h,o,a,l} x ∧
             (B.PairRemoval x →
               (∀ q : B.Presentation x, q.t = 1 → (R.model q).Normalized (B.group x)) →
               R.ResidualInput.{u,v,w,i,u,max u h,o,a,l} x ∧
               ((L.componentClaims C).AllParameters G → ¬ G.Tempered ψ → ¬ B.DistinctGood x →
                 B.PositiveInduction R.linear x ∧ B.UnitaryMembers x)))

end Langlands.Endoscopy.Classification
