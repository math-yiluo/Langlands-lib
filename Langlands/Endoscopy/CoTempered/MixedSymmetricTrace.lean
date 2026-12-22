import Langlands.Endoscopy.CoTempered.MixedBlockLift
import Langlands.Endoscopy.CoTempered.MixedLabelPlane

/-! # The character of a symmetric power against the standard plane -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators.BlockLift
open Langlands.Endoscopy.Parameter GlobalGL _root_.Polynomial
open Langlands.LocalFactor CommonClosure
universe u
set_option maxHeartbeats 1600000

/-- The symmetric power character indexed by degree. -/
def symChar (m : ℕ) (b : SL₂) : ℂ := symmetricTrace m.succPNat b

section Columns
variable (b : SL₂)
private def col (i : Fin 2) : ℂ[X] := C (b.val 0 i) + C (b.val 1 i) * X
private def entry (m j : ℕ) : ℂ := (col b 0 ^ (m-j) * col b 1 ^ j).coeff j

private theorem sum_entry (m : ℕ) : symChar m b = ∑ j ∈ Finset.range (m+1), entry b m j := by
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

private theorem first (m : ℕ) : entry b (m+1) 0 = b.val 0 0 * entry b m 0 := by
  simp only [entry, Nat.sub_zero, pow_zero, mul_one, pow_succ']
  simp [col,add_mul,mul_assoc]

private theorem last (m : ℕ) : entry b m m = b.val 1 1 ^ m := by
  have h : (col b 1).natDegree ≤ 1 := by unfold col; compute_degree!
  have he := coeff_pow_of_natDegree_le (m := m) h
  rw [Nat.mul_one] at he
  rw [entry, Nat.sub_self, pow_zero, one_mul, he]
  simp [col]

private theorem det_col : C (b.val 1 0) * col b 1 = C (b.val 1 1) * col b 0 - 1 := by
  have h := b.property
  rw [Matrix.det_fin_two] at h
  have hc := congrArg (C : ℂ →+* ℂ[X]) h
  rw [map_sub, map_mul, map_mul, map_one] at hc
  unfold col
  linear_combination -hc

private theorem middle (m j : ℕ) (hj : j ≤ m) :
    entry b (m+2) (j+1) = b.val 0 0 * entry b (m+1) (j+1) +
      (b.val 1 1 * entry b (m+1) j - entry b m j) := by
  let P := col b 0 ^ (m-j) * col b 1 ^ j
  have he : col b 0 * (col b 1 * P) = C (b.val 0 0) * (col b 1 * P) +
      X * (C (b.val 1 1) * (col b 0 * P) - P) := by
    have hc := det_col b
    unfold col at hc ⊢
    linear_combination (X * P) * hc
  have hh := congrArg (fun Q : ℂ[X] => Q.coeff (j+1)) he
  rw [coeff_add,coeff_C_mul,coeff_X_mul,coeff_sub,coeff_C_mul] at hh
  have hA : col b 0 * P = col b 0 ^ (m+1-j) * col b 1 ^ j := by
    rw [show m+1-j = (m-j)+1 by omega,pow_succ',mul_assoc]
  have hB : col b 1 * P = col b 0 ^ (m+1-(j+1)) * col b 1 ^ (j+1) := by
    rw [Nat.add_sub_add_right,pow_succ' (col b 1)]
    unfold P
    ring
  have hAB : col b 0 * (col b 1 * P) = col b 0 ^ (m+2-(j+1)) * col b 1 ^ (j+1) := by
    rw [hB,show m+2-(j+1) = (m+1-(j+1))+1 by omega,pow_succ' (col b 0),mul_assoc]
  rw [hAB,hA,hB] at hh
  exact hh

theorem symChar_zero : symChar 0 b = 1 := by
  rw [sum_entry, Finset.sum_range_one,last,pow_zero]

theorem symChar_one : symChar 1 b = Matrix.trace b.val := by
  rw [sum_entry,Finset.sum_range_succ,Finset.sum_range_one,first,last,last,pow_zero,pow_one,
    mul_one,Matrix.trace,Fin.sum_univ_two]
  rfl

/-- The tensor product with the standard plane, including the second summand
when the original degree is positive. -/
theorem symChar_plane (m : ℕ) : symChar (m+1) b * Matrix.trace b.val =
    symChar (m+2) b + symChar m b := by
  have hh := Finset.sum_congr (s₁ := Finset.range (m+1)) rfl
    (fun j hj => middle b m j (Finset.mem_range.mp hj |> Nat.le_of_lt_succ))
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at hh
  have h0 := Finset.sum_range_succ' (entry b (m+1)) (m+1)
  have h1 := Finset.sum_range_succ (entry b (m+1)) (m+1)
  have h2 := Finset.sum_range_succ (entry b (m+2)) (m+2)
  rw [Finset.sum_range_succ' _ (m+1),hh,first b (m+1),last b (m+2),pow_succ'] at h2
  rw [last] at h1
  have ht : Matrix.trace b.val = b.val 0 0 + b.val 1 1 := by
    rw [Matrix.trace,Fin.sum_univ_two]; rfl
  rw [sum_entry,sum_entry,sum_entry,ht]
  linear_combination (b.val 0 0) * h0 + (b.val 1 1) * h1 - h2

theorem symChar_inv (m : ℕ) : symChar m b⁻¹ = symChar m b := by
  have he : Matrix.trace (b⁻¹).val = Matrix.trace b.val := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl, Matrix.trace, Matrix.trace,
      Fin.sum_univ_two,Fin.sum_univ_two,add_comm]
    rfl
  induction m using Nat.twoStepInduction with
  | zero => rw [symChar_zero,symChar_zero]
  | one => rw [symChar_one,symChar_one,he]
  | more m h₀ h₁ =>
    apply add_right_cancel (b := symChar m b)
    rw [← symChar_plane b,← h₀,← symChar_plane b⁻¹,h₁,he]
end Columns

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

theorem symChar_diagonal (w : weilSubgroup F E) (m : ℕ) :
    symChar m ((artinNorm F E).diagonal w) = artinStringTrace (m+1) w := by
  let ν := artinNorm F E
  let x := ν.norm w
  let y : ℂ := ν.half w
  have ht : 0 < x := ν.positive w
  have h : (ν.diagonal w).val = !![y, 0; 0, y⁻¹] :=
    Matrix.SpecialLinearGroup.diag2_coe' (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne')
  rw [sum_entry,← Fin.sum_univ_eq_sum_range,artinStringTrace]
  apply Finset.sum_congr rfl
  intro i _
  change entry (ν.diagonal w) m i.val = _
  simp only [entry,col,h]
  change (((C y + C 0 * X) ^ (m-i.val)) * ((C 0 + C y⁻¹ * X) ^ i.val)).coeff i.val = _
  rw [map_zero,zero_mul,add_zero,zero_add]
  rw [mul_pow,← map_pow,← map_pow,← mul_assoc,← map_mul,coeff_C_mul_X_pow,ite_eq_left rfl]
  change (Real.sqrt x : ℂ) ^ (m-i.val) * (Real.sqrt x : ℂ)⁻¹ ^ i.val =
    ((x ^ ((((m+1 : ℕ) : ℝ) - 1) / 2 - i.val) : ℝ) : ℂ)
  rw [← Complex.ofReal_inv,← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_mul,
    Real.sqrt_eq_rpow,← Real.rpow_neg ht.le,← Real.rpow_mul_natCast ht.le,
    ← Real.rpow_mul_natCast ht.le,← Real.rpow_add ht, Nat.cast_sub (Nat.le_of_lt_succ i.isLt)]
  congr 2
  push_cast
  ring

end Langlands.Endoscopy.CoTempered.MixedOperators.BlockLift
