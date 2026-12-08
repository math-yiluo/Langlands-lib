import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactWeights

/-! # Complex exponent weights and trailing Gram determinants -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Langlands.Archimedean
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator NNReal

set_option backward.isDefEq.respectTransparency false

open private blockIndex paddedTail logTail blockLogWeight sum_index_mul_sub tailGram_pos from Langlands.Representation.NormalizedIntertwining.Archimedean.CompactWeights

variable {N : ℕ} (B : BlockShape N)

/-- On the complex group, consecutive integral decreases in the exponents give a product
of inverse powers of the trailing Gram determinants. -/
theorem exponentWeight_neg_mul_index_complex (ℓ : ℕ) (g : GeneralLinear N ℂ) :
    exponentWeight B (fun i => -((ℓ : ℂ) * (i.val : ℂ))) g =
      ∏ i : Fin B.length, (tailGram B (i.val + 1) g)⁻¹ ^ ℓ := by
  have hlast : logTail B B.length g = 0 := by
    have hpad : paddedTail B B.length (g.val * g.valᴴ) = 1 := by
      ext i j
      simp [paddedTail, Nat.not_le_of_lt (blockIndex B i).isLt]
    rw [logTail, tailGram, hpad, Matrix.det_one, RCLike.one_re, Real.log_one]
  have hexp : (∑ i : Fin B.length, (blockLogWeight B i g : ℂ) *
      -((ℓ : ℂ) * (i.val : ℂ))) =
      ∑ i : Fin B.length, -((ℓ : ℂ) * (logTail B (i.val + 1) g : ℂ)) := by
    calc
      _ = -(ℓ : ℂ) * (∑ i : Fin B.length, (i.val : ℂ) *
          ((logTail B i.val g : ℂ) - (logTail B (i.val + 1) g : ℂ))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [blockLogWeight, Complex.finrank_real_complex, Nat.cast_ofNat,
          Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat]
        ring
      _ = _ := by
        rw [sum_index_mul_sub (fun r => (logTail B r g : ℂ)), hlast,
          Complex.ofReal_zero, mul_zero, sub_zero, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => neg_mul _ _
  rw [exponentWeight, hexp, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.exp_neg, Complex.exp_nat_mul, logTail]
  have hp := tailGram_pos B (i.val + 1) g
  rw [← Complex.ofReal_exp, Real.exp_log hp, inv_pow]
  obtain ⟨p, k, hk⟩ := exists_parabolic_mul_unitary (B := B) g
  have h := tailGram_parabolic_mul_unitary B (i.val + 1) p k
  rw [← hk] at h
  rw [h, RCLike.ofReal_re]
  rfl

end Langlands.NormalizedIntertwining.Archimedean
