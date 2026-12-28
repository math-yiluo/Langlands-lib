import Langlands.Endoscopy.CoTempered.MixedTwoStages
import Langlands.Endoscopy.CoTempered.MixedShortExchange
import Langlands.Endoscopy.CoTempered.StarInducedColumns

/-! # Exchanging a single shorter induction with the negative segment -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet GeneralLinear MixedTwoStages
universe t v k i g r o w u
set_option maxHeartbeats 1800000
namespace MixedBlockExchange

/-- Group every listed pair in this order using the specified linear subgroup. -/
def Groups {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w} (D : TableJacquetData B E W) {n m l : ℕ} (F : Block E n m l) : Prop :=
  ∀ {H M G : B.C.G} (P : TableLevi B E H M n) (Q : TableLevi B E M G m),
    D.levi H n M = some P → D.levi M m G = some Q →
    ∃ L, D.levi H l G = some L ∧ Chart P Q L F
end MixedBlockExchange

/-- Two upward existence hypotheses and tower uniqueness suffice to match
both outer groups. The interchange is needed only on the linear group. -/
def MixedBlockExchangeStatement : Prop :=
  MixedTwoStagesStatement.{t,v,k,i,g,r,o,u} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ {W : Type w} (D : TableJacquetData B E W) (I : Module.End ℕ (TableIrr B →₀ ℕ))
      (n m : ℕ) (Y : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear m E)),
      letI := LocalFieldTopology.generalLinear_nonarchimedean E (n+m)
      D.Tower →
      ((n = 0 ∧ I = LinearMap.id) ∨
        ((∀ G, ∃ H P, D.levi H n G = some P) ∧ (∀ G, ∃ H P, D.levi H m G = some P) ∧
          ∃ (S : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n E))
            (F : Block E n m (n+m)) (F' : Block E m n (n+m)),
            TableJacquetData.InducedColumns.{t,v,k,i,g,max u r,o,w,u} D S I ∧
            MixedBlockExchange.Groups D F ∧ MixedBlockExchange.Groups D F' ∧
            Nonempty ((Block.product.{max g r,u} F S Y).representation.Equiv
              (Block.product.{max g r,u} F' Y S).representation))) →
      MixedShortExchange.Step.{t,v,k,i,g,max u r,o,w,u} D I n Y

#check MixedBlockExchangeStatement
end Langlands.Endoscopy.CoTempered
