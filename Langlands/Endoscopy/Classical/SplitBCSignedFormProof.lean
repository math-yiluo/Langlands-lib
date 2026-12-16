import Langlands.Endoscopy.Classical.SplitBCStatement

/-! # Diagonal congruence with the signed antidiagonal in types B and C -/

namespace Langlands.Endoscopy.SplitBC

/-- The specified change of basis carries the split Gram matrix to the GL twist form. -/
theorem signedForm : SignedFormStatement := by
  intro b n
  dsimp only [signedChange]
  constructor
  · rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
    intro i
    split_ifs <;> simp [isUnit_iff_ne_zero, Complex.I_ne_zero]
  · ext i j
    rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [gram, Matrix.of_apply, Shimura.KottwitzDual.signedAntidiagonal]
    by_cases h : j = i.rev
    · subst j
      simp only [Fin.rev_rev, ↓reduceIte]
      have hs : i.val + i.rev.val + 1 = size b n := by
        rw [Fin.val_rev]
        omega
      generalize i.rev.val = r at hs ⊢
      generalize i.val = k at hs ⊢
      by_cases hi : k < n
      · have hr : ¬ r < n := by cases b <;> simp only [size] at hs <;> omega
        simp [hi, hr, not_le.mpr hi]
      -- The reflected row has the opposite parity in even dimension only.
      by_cases hr : r < n
      · simp only [ite_eq_right hi, ite_eq_left hr, mul_one, Nat.le_of_not_lt hi, and_true]
        cases b
        · rw [ite_eq_left rfl, ← pow_succ]
          apply neg_one_pow_congr
          simp only [size] at hs
          rw [Nat.even_iff, Nat.even_iff]
          omega
        · rw [ite_eq_right (by decide), mul_one]
          apply neg_one_pow_congr
          simp only [size] at hs
          rw [Nat.even_iff, Nat.even_iff]
          omega
      · -- Only the middle line of the odd form remains.
        cases b with
        | sp =>
          simp only [size] at hs
          omega
        | oddSO =>
          simp only [size] at hs
          have hm : k = n := by omega
          simp [hm, hr, ← mul_pow, Complex.I_mul_I]
    · simp [h]

end Langlands.Endoscopy.SplitBC
