import Langlands.Endoscopy.CoTempered.StarTableLift
import Langlands.Endoscopy.CoTempered.StarJacquetAction

/-! # Normalized induction on the packet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General
universe t v k i g r o w u

/-- Finite composition series of the actual induced representations for
one segment factor, at every parabolic of the indicated rank. -/
def TableJacquetData.FiniteInduction {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    {E : Type u} [Field E] [TopologicalSpace E] {W : Type w}
    (D : TableJacquetData B E W) (ρ : W) (d : ℕ) : Prop :=
  ∀ H H' L, D.levi H (D.rank ρ) H' = some L → ∀ τ : B.S.Irr H',
    ∃ (n : ℕ) (s : ObjectRepFiltration (L.induced (D.seg ρ d) τ).obj n), s.HasSimpleFactors

/-- The Witt tower and finite length determine an induction operator on
the direct sum of the irreducible labels of all groups in the table. -/
def StarTableInductionStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w} (D : TableJacquetData B E W) (ρ : W) (d : ℕ),
    D.Tower → D.FiniteInduction ρ d → ∃! I, D.ActualInduction ρ d I

end Langlands.Endoscopy.CoTempered
