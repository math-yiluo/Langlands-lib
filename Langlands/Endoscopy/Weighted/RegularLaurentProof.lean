import Langlands.Endoscopy.Weighted.RegularLaurent
import Langlands.Endoscopy.Weighted.RegularCoverProof
import Langlands.Endoscopy.Weighted.CoverReductionProof
import Langlands.Endoscopy.Weighted.CoverTorusMeasuresProof
import Langlands.Endoscopy.Weighted.EquisingularComparisonProof

/-! # Regular group comparison from two Lie inputs on one field: proof -/

namespace Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection RationalLie ValuativeRel

universe v w e k a b d s t u z r f

/-- The identity of the regular sums, a comparison family with its two
evaluation identities, and equality of the two linear forms on the regular
span, from weighted facet independence, the two Laurent Lie inputs and a
geometric presentation at every regular generator. -/
theorem regularLaurent : RegularLaurentStatement.{v,w,e,k,a,b,d,s,t,u,z,r,f} := by
  intro H E _ _ U _ N hp hg hs hn ι P hG
  let G := fun i j => Classical.choice (hG i j)
  obtain ⟨h, c, hreg, heval⟩ := regularCover.{v,w,e,k,a,b,d,s,t,u,z,r,f}
    coverReduction_proof coverTorusMeasures H U N hp hg ι P G
    (fun i j => (G i j).standard_of_laurent hs) (fun i j => (G i j).paired_of_laurent hn)
  refine ⟨h, c, hreg, heval, fun i δ hδ => eq_of_mem_regularSpan ?_ hδ⟩
  intro j hj
  let x : (P i).L.rows.regular := ⟨j, hj⟩
  exact (heval i x).1.trans ((h i x).trans (heval i x).2.symm)

end Langlands.Endoscopy.Weighted.Unramified
