import Langlands.Endoscopy.CoTempered.LocalHalving

/-! # Invariance of the distinguished test under a change of splitting -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification
universe u v w i g r o a

/-- One splitting suffices, even if the indexing and matching of
constituents with the target packet are chosen anew. -/
def StarOneSplittingStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x), (B.packet x).MultiplicityFree →
    ∀ (N M : p.Counts) (S : R.Splitting p N) (T : R.Splitting p M),
      R.Distinguished p N S → R.Distinguished p M T

end Langlands.Endoscopy.CoTempered
