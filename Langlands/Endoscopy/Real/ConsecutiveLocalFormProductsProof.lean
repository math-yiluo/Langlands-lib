import Langlands.Endoscopy.Real.LocalFormProductProof

/-! # Comparing local forms in consecutive degrees -/

set_option autoImplicit false

namespace Langlands.Endoscopy.Real

universe u v i j u' v' i' j'

/-- The two scalar equations in AGIKMS Lemma E.3.1 force agreement at every real place. -/
theorem consecutiveLocalFormProducts :
    ConsecutiveLocalFormProductsStatement.{u,v,i,j,u',v',i',j'} := by
  intro A S A' S' _ _ _ _ F F' c b hcard hp hl hp' hl'
  have hc := localFormProduct F c b hp hl
  have hb := localFormProduct F' c b hp' hl'
  rw [hcard, pow_succ, ← mul_assoc, hc, one_mul] at hb
  rw [hb, one_pow, mul_one] at hc
  refine ⟨hc, hb, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hl.distinguished, hc, one_smul]
  · intro a
    rw [hl.auxiliary a, hb, one_smul]
  · rw [hl'.distinguished, hc, one_smul]
  · intro a
    rw [hl'.auxiliary a, hb, one_smul]

end Langlands.Endoscopy.Real
