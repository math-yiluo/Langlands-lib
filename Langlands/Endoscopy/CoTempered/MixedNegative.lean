import Langlands.Endoscopy.CoTempered.StarTableEmbedding

/-! # A residual embedding for the singleton derivative -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear StarTableQuotient
universe t v k i g r o u w

/-- Given a nonzero map into the induction with residual representation `N`,
a singleton Jacquet column identifies an irreducible mapping into `N` itself. -/
def MixedNegativeStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ {W : Type w} (D : TableJacquetData B E W) (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)),
      D.Actual jac → ∀ (b : W) (d : ℕ) (x : TableIrr B) {H : B.C.G}
        (L : TableLevi B E x.1 H (D.rank b)), D.levi x.1 (D.rank b) H = some L →
      letI := LocalGroup.isNonarchimedean (B.Y.group x.1)
      let π := (B.Y.group x.1).model x.2
      IsUnimodularModulus L.U L.closed → IsAdmissible (jacquet L π).representation →
      (D.seg b d).IsIrreducible → ∀ (N : SmoothRep.{0,g,max g r} ℂ (B.Y.group H).X),
      (∃ f : π.representation.IntertwiningMap (L.induceTensor (D.seg b d) N).representation, f ≠ 0) →
      ∀ y, jac b d (Finsupp.single x 1) = Finsupp.single y 1 →
        ∃ z : B.S.Irr H, y = tableFiber B H z ∧
          ∃ i : ((B.Y.group H).model z).representation.IntertwiningMap N.representation, i ≠ 0

#check MixedNegativeStatement
end Langlands.Endoscopy.CoTempered
