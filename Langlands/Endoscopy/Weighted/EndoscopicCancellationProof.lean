import Langlands.Endoscopy.Weighted.IntegralNormalization

namespace Langlands.Endoscopy.Weighted

/-- Uniform rescaling preserves the identity exactly when the scales agree on
    the support of the coefficients. -/
theorem endoscopicCancellation : EndoscopicCancellationStatement := by
  classical
  intro S _ k A hA B
  constructor
  · intro h s hs
    have htest : (A : ℂ) * k s = k s * (B s : ℂ) := by
      simpa [mul_ite] using (h (k s) (fun t => if t = s then 1 else 0)).mpr (by simp [mul_ite])
    apply Complex.ofReal_injective
    apply mul_left_cancel₀ hs
    rw [← htest, mul_comm]
  · intro h J T
    have hsum : ∑ s, k s * ((B s : ℂ) * T s) = (A : ℂ) * ∑ s, k s * T s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : k s = 0
      · simp [hs]
      · rw [h s hs, mul_left_comm]
    rw [hsum]
    exact ⟨mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hA), congrArg ((A : ℂ) * ·)⟩

end Langlands.Endoscopy.Weighted
