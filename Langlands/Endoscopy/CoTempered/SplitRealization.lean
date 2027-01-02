import Langlands.Endoscopy.Classification.LocalIntertwining

/-! # Realized counts on a multiplicity-free packet -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification
universe u v w i g r o a

/-- Given compatibility, the pairing condition holds for every count which
splits the concrete induced representation, including a new ordering of its factors. -/
def SplitRealizationStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x), (B.packet x).MultiplicityFree →
    R.Compatible x → ∀ N : p.Counts, R.Realizes p N ↔ Nonempty (R.Splitting p N)

end Langlands.Endoscopy.CoTempered
