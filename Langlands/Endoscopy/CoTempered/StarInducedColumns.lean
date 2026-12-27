import Langlands.Endoscopy.CoTempered.StarJacquetExpansion

/-! # Induction columns for a fixed GL representation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
universe t v k i g r o w u

/-- At every listed Levi the induction column is the full ambient
constituent vector of the normalized induction of `S` with the input. -/
def TableJacquetData.InducedColumns {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    {E : Type u} [Field E] [TopologicalSpace E] {W : Type w} (D : TableJacquetData B E W)
    {n : ℕ} (S : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E))
    (A : Module.End ℕ (TableIrr B →₀ ℕ)) : Prop :=
  ∀ G H L, D.levi G n H = some L → ∀ b : B.S.Irr H,
    StarConstituents (L.induced S b) (A (Finsupp.single (tableFiber B H b) 1))

/-- Existence and uniqueness of an induction operator from individual
admissible finite-length inductions over a tower. -/
def StarInducedColumnsStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w} (D : TableJacquetData B E W) {n : ℕ}
    (S : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E)), D.Tower →
    (∀ (H : B.C.G) (b : B.S.Irr H), ∃ G L, D.levi G n H = some L ∧
      (L.induced S b).IsAdmissible ∧ (L.induced S b).HasFiniteLength) →
    ∃! A, D.InducedColumns S A

end Langlands.Endoscopy.CoTempered
