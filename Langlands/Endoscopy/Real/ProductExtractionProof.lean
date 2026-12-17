import Langlands.Endoscopy.Real.RestrictedTrace

/-! # From the restricted comparison to the product of local forms -/

set_option autoImplicit false

namespace Langlands.Endoscopy.Real.RestrictedTrace

universe k u i j r s

/-- Extend the comparison from a separating real tuple to all pure tests,
keeping the retained finite factors on both sides. -/
theorem productExtraction : ProductExtractionStatement.{k,u,i,j,r,s} := by
  intro P A S _ _ D F T hc hn hf hs hd ha
  obtain ⟨v, hv, hex⟩ := hc.separator
  obtain ⟨b₀, h₀, hiso⟩ := hs v hv hex
  intro x y z
  let b : RealTuple F := ⟨x, y⟩
  let N := ∏ t, (F.finite t).twisted (z t)
  let B := ∏ t, (F.finite t).stable (z t)
  have hsep : b₀.twisted * N = b₀.stable * B := by
    have h := hc.pullback _ (hiso z)
    rw [ComparisonData.twisted, hn.operator, hf.transfer, hf.twisted, hf.stable,
      hn.measures.1, hn.measures.2, finprod_eq_one_of_forall_eq_one hn.unitTwisted,
      finprod_eq_one_of_forall_eq_one hn.unitStable] at h
    simpa only [Complex.ofReal_one, one_mul, mul_one] using h
  have hcross : b.twisted * b₀.stable = b₀.twisted * b.stable := by
    have haux := Finset.prod_congr (s₁ := Finset.univ) rfl
      fun a _ => ha a (b.y a) (b₀.y a)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at haux
    unfold RealTuple.twisted RealTuple.stable
    rw [mul_mul_mul_comm, hd b.x b₀.x, haux, mul_mul_mul_comm]
  change b.twisted * N = b.stable * B
  apply mul_left_cancel₀ h₀
  rw [mul_left_comm, hsep, ← mul_assoc, hcross, mul_assoc]

end Langlands.Endoscopy.Real.RestrictedTrace
