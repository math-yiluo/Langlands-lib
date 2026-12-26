import Langlands.Endoscopy.CoTempered.StarBoundedDistinguished
import Langlands.Endoscopy.CoTempered.StarBoundedInputsProof

/-! # Transport of the one-summand test along restriction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification StarBounded
universe u v w i g r o a

set_option maxHeartbeats 1500000 in
/-- At a key within the bound, ECR2 restricts to the cut assignment, and a
distinguished summand for the cut assignment is one for the original packet:
the restricted operators are the original normalized operators and extensions. -/
theorem starBoundedDistinguished : StarBoundedDistinguishedStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ L N K x hx
  constructor
  · intro h s f hf k hk
    exact (endoscopic (L.transfer K) hx s k).trans
      ((h s f hf k hk).trans (distribution (L.table K) hx s f).symm)
  · intro h q one C real S j
    let p := (presentation (L.table K) N x).symm q
    obtain ⟨b,hb⟩ := h p one (restrictCounts p hx C)
      (restrictRealizes p hx (L.ops K) C real) (fun c => S (rep p c))
      ⟨j,residual_le p hx⟩
    exact ⟨b,hb⟩

end Langlands.Endoscopy.CoTempered
