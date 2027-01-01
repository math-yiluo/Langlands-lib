import Langlands.Endoscopy.Classification.LocalPrincipalReduction
import Langlands.Endoscopy.Classification.LocalPrincipalSignsProof

/-! # The principal signed sum on the packet system -/

namespace Langlands.Endoscopy.Classification.LocalSystem
open PrincipalCuts PacketTable TwistedAubert
universe u v w i g r o a b d l

/-- Principal transfer commutes with Aubert duality under the classical normalization
and the Jacquet and induction comparisons for the same parabolic data. -/
theorem principalReduction : PrincipalReductionStatement.{u,v,w,i,g,r,o,a,b,d,l} := by
  intro W _ _ L K n U x h c p _ E H Y A hNorm hJac hInd v hv f t hm
  let F := fun q => (A.ordinary q).termSum v (restrict ((L.table K).group x) t.val)
  change (∑ s : Cuts x.G.degree with reflect s = s, (-1 : ℂ) ^ rank s * Y.cutTerm s f) = _
  refine Eq.trans ?_ (((signs x.G).2 F).trans ?_)
  · refine Finset.sum_congr rfl fun s hs => ?_
    have hStable := (Finset.mem_filter.mp hs).2
    rw [hInd s hStable v (hJac s hStable v hv) f t hm]
  · unfold F
    simp only [Ordinary.termSum, Duality.realize, Finsupp.linearCombination_apply, Finsupp.sum,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [hNorm π t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    exact mul_left_comm _ _ _

end Langlands.Endoscopy.Classification.LocalSystem
