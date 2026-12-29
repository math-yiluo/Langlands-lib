import Langlands.Endoscopy.Classification.LocalPrincipalInduction
import Langlands.Endoscopy.Classification.LocalPrincipalSignsProof

/-! # Principal induction on matching constant terms -/

namespace Langlands.Endoscopy.Classification.PacketTable.GLComparison
open PrincipalCuts
universe u v w i g r o a b d

theorem principalInduction : InductionStatement.{u,v,w,i,g,r,o,a,b,d} := by
  intro W _ _ K B D x z p _ E H Y A hp hc ho ht s hs v hj f t hm
  have hm' := hc s hs f t ((hp f t).mp hm)
  rw [ht s hs f, hj _ (fun b => (A.descent (project x.G s b)).data.constant
    (restrict (B.group x) t.val)) hm']
  refine Finset.sum_congr rfl fun b hb => ?_
  have hi := (signs x.G).1 s hs b hb
  simp only [Ordinary.jacSum, Ordinary.termSum, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_apply, Pi.smul_apply, ho _ hi]

end Langlands.Endoscopy.Classification.PacketTable.GLComparison
