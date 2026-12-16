import Langlands.MathlibBase

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Langlands.Shimura.HarrisClozel

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℚ

/-- Rational orthogonality for the form with ones on the opposite diagonal. -/
def IsAntiDiagonalIsometry (g : Mˣ) : Prop :=
  ∀ i j, (g⁻¹ : Mˣ).val i j = g.val j.rev i.rev

private def scalePair (i k : Fin n) : ℚ :=
  if k = i then (if i = i.rev then -1 else 2) else if k = i.rev then 1/2 else 1

private theorem scalePair_rev (i k : Fin n) : scalePair i k * scalePair i k.rev = 1 := by
  have h : k.rev = i ↔ k = i.rev := by rw [← Fin.rev_inj (i := k) (j := i.rev), Fin.rev_rev]
  by_cases e : k = i
  · subst k
    by_cases h' : i = i.rev
    · rw [← h']
      norm_num [scalePair, ← h']
    · norm_num [scalePair, h', Ne.symm h']
  · by_cases e' : k = i.rev
    · subst k
      norm_num [scalePair, e, Ne.symm e]
    · simp [scalePair, h, e, e']

private def pairIsometry (i : Fin n) : Mˣ where
  val := Matrix.diagonal (scalePair i)
  inv := Matrix.diagonal (fun k => scalePair i k.rev)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    exact Eq.trans (congrArg Matrix.diagonal (funext (scalePair_rev i))) Matrix.diagonal_one
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    exact Eq.trans (congrArg Matrix.diagonal (funext fun k => (mul_comm _ _).trans
      (scalePair_rev i k))) Matrix.diagonal_one

private theorem pairIsometry_orthogonal (i : Fin n) : IsAntiDiagonalIsometry (pairIsometry i) := by
  intro j k
  change Matrix.diagonal (fun l => scalePair i l.rev) j k = Matrix.diagonal (scalePair i) k.rev j.rev
  by_cases h : j = k
  · subst k
    simp
  · simp [h, Ne.symm h]

private def allOnes (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun _ _ => 1

private theorem allOnes_sq : allOnes n * allOnes n = (n : ℚ) • allOnes n := by
  ext i j
  simp [Matrix.mul_apply, allOnes]

private def reflectionMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  1 - (2 / (n : ℚ)) • allOnes n

private theorem reflectionMatrix_sq (hn : n ≠ 0) : reflectionMatrix n * reflectionMatrix n = 1 := by
  have h : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have he : 2 / (n : ℚ) * (2 / n) * n = 2 / n + 2 / n := by field_simp; ring
  unfold reflectionMatrix
  rw [sub_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm, allOnes_sq,
    smul_smul, smul_smul, he, add_smul]
  abel

private def reflection (hn : n ≠ 0) : Mˣ :=
  ⟨reflectionMatrix n, reflectionMatrix n, reflectionMatrix_sq hn, reflectionMatrix_sq hn⟩

private theorem reflection_orthogonal (hn : n ≠ 0) : IsAntiDiagonalIsometry (reflection hn) := by
  intro i j
  change reflectionMatrix n i j = reflectionMatrix n j.rev i.rev
  simp [reflectionMatrix, Matrix.one_apply, allOnes, eq_comm]

variable (S : Subalgebra ℚ (Matrix (Fin n) (Fin n) ℚ))
  (hS : ∀ g : (Matrix (Fin n) (Fin n) ℚ)ˣ, IsAntiDiagonalIsometry g → g.val ∈ S)
include hS

private theorem diagonal_single_mem (i : Fin n) : Matrix.single i i 1 ∈ S := by
  have hd := S.sub_mem (hS (pairIsometry i) (pairIsometry_orthogonal i)) S.one_mem
  by_cases h : i = i.rev
  · suffices he : Matrix.single i i 1 = (-1/2 : ℚ) • ((pairIsometry i).val - 1) by
      rw [he]
      exact S.smul_mem hd _
    ext j k
    change _ = ((-1/2 : ℚ) • (Matrix.diagonal (scalePair i) - 1)) j k
    by_cases hj : j = i
    · subst j
      by_cases hik : i = k
      · subst k
        norm_num [scalePair, ← h]
      · simp [hik]
    · simp [Matrix.diagonal_apply, Matrix.one_apply, scalePair, ← h, hj, Ne.symm hj]
  · have hd' := S.sub_mem (hS (pairIsometry i.rev) (pairIsometry_orthogonal i.rev)) S.one_mem
    suffices he : Matrix.single i i 1 = (4/3 : ℚ) • ((pairIsometry i).val - 1) +
        (2/3 : ℚ) • ((pairIsometry i.rev).val - 1) by
      rw [he]
      exact S.add_mem (S.smul_mem hd _) (S.smul_mem hd' _)
    ext j k
    change _ = ((4/3 : ℚ) • (Matrix.diagonal (scalePair i) - 1) +
      (2/3 : ℚ) • (Matrix.diagonal (scalePair i.rev) - 1)) j k
    by_cases hjk : j = k
    · subst k
      by_cases hj : j = i
      · subst j
        norm_num [Matrix.single_apply, scalePair, h, Ne.symm h]
      · by_cases hr : j = i.rev <;>
          norm_num [Matrix.single_apply, scalePair, h, Ne.symm h, hj, Ne.symm hj, hr]
    · have hnot : ¬ (i = j ∧ i = k) := fun h => hjk (h.1.symm.trans h.2)
      simp [hnot, hjk]

/-- A rational subalgebra containing the isometries of the opposite-diagonal
form contains every matrix unit. -/
theorem single_mem_of_antiDiagonalIsometries (i j : Fin n) : (Matrix.single i j 1 : M) ∈ S := by
  have hn : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
  have he : allOnes n ∈ S := by
    have h := S.sub_mem S.one_mem (hS (reflection hn) (reflection_orthogonal hn))
    change (1 : M) - (1 - (2 / (n : ℚ)) • allOnes n) ∈ S at h
    rw [sub_sub_cancel] at h
    have h' : 2 / (n : ℚ) ≠ 0 := div_ne_zero (by norm_num) (by exact_mod_cast hn)
    simpa only [inv_smul_smul₀ h'] using S.smul_mem h (2 / (n : ℚ))⁻¹
  have h := S.mul_mem (S.mul_mem (diagonal_single_mem S hS i) he) (diagonal_single_mem S hS j)
  simpa [Matrix.single_mul_mul_single, allOnes] using h

end Langlands.Shimura.HarrisClozel
