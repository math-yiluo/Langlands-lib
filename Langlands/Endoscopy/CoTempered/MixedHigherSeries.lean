import Langlands.Endoscopy.CoTempered.StarPairSeries

/-! # Higher Jacquet operators on the shortened segment -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet GeneralLinear
open scoped Classical
universe t v k i g r o w u
set_option maxHeartbeats 2000000

/-- An off-endpoint projection passes through induction. In particular,
above the full segment this holds for both single deletions as well as
the full segment and its interior. -/
def MixedHigherSeriesStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ {W : Type w} (D : TableJacquetData B E W) (ρ : W)
      (attached : W → ∀ n, SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E) → Prop),
    D.SegAttached T attached → 0 < D.rank ρ → D.Tower →
    ∀ (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)), D.Actual jac → ∀ e,
      (∀ (l p q : ℕ) (A : Module.End ℕ (TableIrr B →₀ ℕ)) U Z,
        TableJacquetData.EndSeries.{t,v,k,i,g,r,o,w,u} D ρ l p q A U Z →
        p ≠ e → q ≠ e → Commute (jac ρ e) A) ∧
      ∀ d (A U Z I : Module.End ℕ (TableIrr B →₀ ℕ)),
        TableJacquetData.PairSeries.{t,v,k,i,g,r,o,w,u} D ρ d A U Z I →
        d < e → Commute (jac ρ e) A ∧ Commute (jac ρ e) U ∧
          Commute (jac ρ e) Z ∧ Commute (jac ρ e) I

#check MixedHigherSeriesStatement
end Langlands.Endoscopy.CoTempered
