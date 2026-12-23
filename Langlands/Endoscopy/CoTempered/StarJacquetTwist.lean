import Langlands.Endoscopy.CoTempered.TableDerivative

/-! # Determinant comparison for the divided Jacquet coefficients -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR ECR.DerivativeRank
open scoped Classical
universe t v k i g r o w u

/-- The component character is trivial on the radical and pulls back from
just the residual classical group on each selected Levi. -/
structure TableJacquetData.Signs {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K}
    {E : Type u} [Field E] [TopologicalSpace E] {W : Type w} (D : TableJacquetData B E W) where
  χ : ∀ H, (B.Y.group H).X →* ℂˣ
  component : ∀ H z, (χ H z : ℂ) = if z ∈ (B.Y.group H).identity then 1 else -1
  radical : ∀ H m H' P, D.levi H m H' = some P → P.U ≤ (χ H).ker
  residual : ∀ H m H' P, D.levi H m H' = some P → ∀ z : P.M, χ H z.val = χ H' (P.equiv z).2

/-- With packet actions at the two keys, a comparison is available for
any power and segment. There is no support or integrality assumption. -/
def StarJacquetTwistStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w} (D : TableJacquetData B E W), D.Signs →
    ∀ (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)), D.Actual jac →
    ∀ x y : Key K, (B.group x).haar.Regular → (B.group y).haar.Regular →
    ∀ (s : B.S.DetTwist (B.P x).group) (t' : B.S.DetTwist (B.P y).group)
      (ρ : W) (d n : ℕ),
    let A := coeff (jac ρ d) n (tableFiber B (B.P x).group) (tableFiber B (B.P y).group)
    s.Commutes t' A ∧ (B.Action x s → B.Action y t' →
      Nonempty (B.S.TwistComparison (B.packet x) (B.packet y) A))

end Langlands.Endoscopy.CoTempered
