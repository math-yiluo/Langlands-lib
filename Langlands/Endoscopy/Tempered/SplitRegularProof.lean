import Langlands.Endoscopy.Tempered.SplitRegularStatement
import Langlands.Endoscopy.Classical.SplitBCTorusProof
import Langlands.Endoscopy.Classical.SplitBCConjugationProof

noncomputable section

namespace Langlands.Endoscopy.SplitBC
open scoped _root_.Matrix
universe u
variable {n : ℕ} (b : Family) (F : Type u) [Field F] (i : Fin n)

private theorem trace_pair : simpleTrace b F i =
    if i.val + 1 < n then 2 else if b = .sp then 1 else 4 := by
  rw [simpleTrace, negativeSimple, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, rootVector]
  by_cases h : b = .sp ∧ i.val + 1 = n
  · obtain ⟨rfl, hi⟩ := h
    simp [hi]
  have hne : (row b i).rev ≠ nextCol b i := by
    intro he
    apply h
    rw [Fin.ext_iff, Fin.val_rev] at he
    cases b <;> simp [row, nextCol, size] at * <;> omega
  have hne' : row b i ≠ (nextCol b i).rev := by
    intro he
    exact hne (by rw [he, Fin.rev_rev])
  rw [ite_eq_right h, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_single_mul, Matrix.trace_single_mul]
  simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.single_apply, hne, hne',
    Ne.symm hne, Ne.symm hne', and_self, ite_true, ite_false, one_smul]
  by_cases hi : i.val + 1 < n
  · have hj : i.val + 1 ≠ n := by omega
    norm_num [hi, hj]
  · have hj : i.val + 1 = n := by omega
    cases b
    · exact False.elim (h ⟨rfl, hj⟩)
    · norm_num [hj]

variable [CharZero F]

private theorem root_scale : (simpleRoot b i (regularScale b n F)).val = simpleTrace b F i := by
  rw [trace_pair, simpleRoot]
  split
  next hi =>
    let k := if b = .oddSO then 2 else 0
    change ((Units.mk0 (2 : F) two_ne_zero ^ (n - (i.val + 1) + k) /
      Units.mk0 (2 : F) two_ne_zero ^ (n - (i.val + 1 + 1) + k) : Fˣ) : F) = 2
    rw [show n - (i.val + 1) + k = (n - (i.val + 1 + 1) + k) + 1 by omega,
      pow_succ', mul_div_cancel_right]
    rfl
  next hi =>
    have hj : n - (i.val + 1) = 0 := by omega
    cases b <;> norm_num [hi, regularScale, hj]

omit [CharZero F] in
private theorem conj_negative (t : Fin n → Fˣ) :
    (diagonal b t).val * negativeSimple b F i * ((diagonal b t)⁻¹).val =
      (simpleRoot b i t).val⁻¹ • negativeSimple b F i := by
  have h : (diagonal b t⁻¹).val * rootVector b F i * ((diagonal b t⁻¹)⁻¹).val =
      (simpleRoot b i t⁻¹).val • rootVector b F i := by
    rw [(diagonal_semiconj_rootVector b i t⁻¹).eq, Units.mul_inv_cancel_right]
  have ht := congrArg Matrix.transpose h
  have hd (s : Fin n → Fˣ) : (diagonal b s).valᵀ = (diagonal b s).val :=
    Matrix.diagonal_transpose _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, map_inv, inv_inv, hd, ← map_inv,
    hd, map_inv, Matrix.transpose_smul, map_inv, Units.val_inv_eq_inv_val, ← mul_assoc] at ht
  rw [negativeSimple, Matrix.mul_smul, Matrix.smul_mul, ht, smul_comm]

theorem splitRegular : SplitRegularStatement.{u} := by
  intro F _ _ b n
  let t := regularScale b n F
  refine ⟨trace_pair b F, ⟨diagonal b t, (torusStatement F b n).2.1 t⟩, ⟨t, rfl⟩, rfl, ?_⟩
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (conj_negative b F i t).trans (by rw [show t = regularScale b n F from rfl, root_scale])

end Langlands.Endoscopy.SplitBC
