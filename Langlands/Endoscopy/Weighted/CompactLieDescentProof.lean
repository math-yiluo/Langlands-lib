import Langlands.Endoscopy.Weighted.CompactLieDescent
import Langlands.Endoscopy.Weighted.CentralProjection.DescentProjectionProof
import Langlands.Endoscopy.Weighted.InducedPairsProof

/-! # Proof of the Lie comparison for a compact argument -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open CentralProjection

universe t u v w a b i j k

/-- The comparison follows from the central projection and the
comparison of the two reindexed sums over the common elliptic indices. -/
theorem compactLieDescent_of_inputs
    (proj : DescentProjectionStatement.{0,0,t,0,0,0})
    (pairs : InducedPairsStatement.{u,v,w,t}) :
    CompactLieDescentStatement.{t,u,v,w,a,b,i,j,k} := by
  intro E _ _ U _ p _ hp P hs hn
  rw [P.ordinary_eq hs, ← P.innerValues.sum_eq]
  exact (pairs P.X P.C P.spaces P.π P.pair P.values P.sI P.sJ
    (fun x => (P.projected hp proj x).1) (fun x => (P.projected hp proj x).2) hn).2.2

/-- The ordinary Lie expression equals J at every compact argument. -/
theorem compactLieDescent : CompactLieDescentStatement.{t,u,v,w,a,b,i,j,k} :=
  compactLieDescent_of_inputs descentProjection inducedPairs

end Langlands.Endoscopy.Weighted
