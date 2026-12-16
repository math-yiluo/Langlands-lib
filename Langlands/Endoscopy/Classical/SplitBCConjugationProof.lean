import Langlands.Endoscopy.Classical.SplitBCStatement
import Langlands.Endoscopy.Classical.SplitBCRootProof

/-! # Diagonal conjugation on the pinned roots of split Sp and odd SO -/

namespace Langlands.Endoscopy.SplitBC

universe u
variable {n : ℕ} {F : Type u} [Field F] (b : Family) (i : Fin n) (t : Fin n → Fˣ)

/-- Antidiagonal partners have reciprocal weights, including the fixed middle position. -/
theorem weight_rev (j : Index b n) : weight b j.rev t = (weight b j t)⁻¹ := by
  have hd : 2 * n ≤ size b n := by cases b <;> simp [size]
  by_cases hj : j.val < n
  · have hr : ¬ j.rev.val < n := by rw [Fin.val_rev]; omega
    simp [weight, hr, hj, -Fin.val_rev]
  · by_cases hr : j.rev.val < n <;> simp [weight, hr, hj, -Fin.val_rev]

/-- The adjacent diagonal entries recover the prescribed simple-root character. -/
theorem weight_row_div_weight_nextCol :
    weight b (row b i) t / weight b (nextCol b i) t = simpleRoot b i t := by
  have hr : weight b (row b i) t = t i := by
    rw [weight, dite_eq_left (show (row b i).val < n from i.isLt)]
    rfl
  rw [hr, simpleRoot]
  by_cases h : i.val + 1 < n
  · rw [dite_eq_left h, weight, dite_eq_left (show (nextCol b i).val < n from h)]
    rfl
  rw [dite_eq_right h]
  cases b with
  | sp =>
    have hc : nextCol .sp i = (row .sp i).rev := by
      rw [Fin.ext_iff, Fin.val_rev]
      simp only [nextCol, row, size]
      omega
    rw [hc, weight_rev, hr]
    simp [div_eq_mul_inv, sq]
  | oddSO =>
    have hc : ¬ (nextCol .oddSO i).rev.val < n := by
      rw [Fin.val_rev]
      simp only [nextCol, size]
      omega
    have hn : ¬ (nextCol .oddSO i).val < n := h
    simp [weight, hn, hc, -Fin.val_rev]

private theorem diagonal_semiconj_single {r c : Index b n} {a : Fˣ}
    (h : weight b r t / weight b c t = a) :
    SemiconjBy (diagonal b t).val (Matrix.single r c 1) (a.val • Matrix.single r c 1) := by
  change Matrix.diagonal (fun j => (weight b j t).val) * Matrix.single r c 1 =
    (a.val • Matrix.single r c 1) * Matrix.diagonal (fun j => (weight b j t).val)
  ext j k
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.single_apply]
  split
  next he =>
    obtain ⟨rfl, rfl⟩ := he
    simp only [smul_eq_mul, mul_one]
    exact congrArg Units.val (div_eq_iff_eq_mul.mp h)
  next => simp

/-- The reflected matrix unit has the same character as the adjacent one. -/
theorem diagonal_semiconj_rootVector :
    SemiconjBy (diagonal b t).val (rootVector b F i)
      ((simpleRoot b i t).val • rootVector b F i) := by
  have h := weight_row_div_weight_nextCol b i t
  have h₁ := diagonal_semiconj_single b t h
  rw [rootVector]
  split
  · simpa only [sub_zero] using h₁
  · rw [smul_sub]
    refine h₁.sub_right (diagonal_semiconj_single b t ?_)
    rw [weight_rev, weight_rev, inv_div_inv, h]

/-- Conjugation by the given GL unit scales the parameter by the simple root. -/
theorem conjugation : ConjugationStatement.{u} := by
  intro F _ _ b n i t x
  have h : SemiconjBy (diagonal b t).val (x • rootVector b F i)
      (((simpleRoot b i t).val * x) • rootVector b F i) := by
    rw [mul_comm, mul_smul]
    exact (diagonal_semiconj_rootVector b i t).smul_right x
  -- Apply the same relation to the polynomial 1 + Y + Y²/2 with Y = x • X.
  have hx : SemiconjBy (diagonal b t).val (rootMatrix b i x)
      (rootMatrix b i ((simpleRoot b i t).val * x)) := by
    rw [rootMatrix_expansion, rootMatrix_expansion]
    refine ((SemiconjBy.one_right _).add_right h).add_right ?_
    simpa only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, div_mul_eq_mul_div, one_mul, sq]
      using (h.mul_right h).smul_right ((1 : F) / 2)
  rw [hx.eq, Units.mul_inv_cancel_right]

end Langlands.Endoscopy.SplitBC
