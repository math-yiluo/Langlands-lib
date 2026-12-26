import Langlands.Endoscopy.CoTempered.StarTableLift

/-! # Jacquet multiplicity of a constituent of a unitary induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear Finsupp
universe t v k i g r o w u

/-- If an irreducible class occurs in an admissible unitary induction,
the normalized Jacquet module contains the specified inducing class. -/
def InitialReciprocityStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ {W : Type w} (D : TableJacquetData B E W) (ρ : W) (d : ℕ)
      (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)) (I : Module.End ℕ (TableIrr B →₀ ℕ)),
      D.Actual jac → D.ActualInduction ρ d I →
      (D.seg ρ d).IsIrreducible → (D.seg ρ d).IsAdmissible →
      ∀ (q p : TableIrr B),
      (∀ L, D.levi p.1 (D.rank ρ) q.1 = some L →
        letI := LocalGroup.isNonarchimedean (B.Y.group p.1)
        IsUnimodularModulus L.U L.closed ∧ (L.induced (D.seg ρ d) q.2).IsAdmissible ∧
        IsUnitarizable (L.induced (D.seg ρ d) q.2).representation) →
      single p 1 ≤ I (single q 1) → single q 1 ≤ jac ρ d (single p 1)

end Langlands.Endoscopy.CoTempered
