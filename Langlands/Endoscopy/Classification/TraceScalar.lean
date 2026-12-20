import Langlands.Endoscopy.Classification.LocalIntertwining

/-! # The scalar relation from the distributional one at a multiplicity-free packet -/

noncomputable section
namespace Langlands.Endoscopy.Classification

universe u v w i g r o a

/-- AGIKMS Lemma 1.10.2, passage from (A-LIR) to (LIR), when the packet at `x`
is multiplicity free. Every embedding of every marked summand of a realized
induction then carries the pairing scalar, for every word. -/
def TraceScalarStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) (x : Key K),
    (B.group x).haar.Regular → D.ECR2 x → R.ALIR x → (B.packet x).MultiplicityFree →
    ∀ (p : B.Presentation x) (N : p.Counts), Nonempty (R.Splitting p N) → R.Acts p N

end Langlands.Endoscopy.Classification
