import Langlands.Endoscopy.Tempered.SplitPinnedStatement
import Langlands.Endoscopy.Tempered.SplitRegularProof
import Langlands.Endoscopy.Classical.SplitBCRootProof
import Langlands.Endoscopy.Classical.SplitBCWhittakerProof

noncomputable section
namespace Langlands.Endoscopy.SplitBC
open scoped _root_.Matrix
universe u

namespace Pinned
variable {F : Type u} [Field F] {d : ℕ} {X : Matrix (Fin d) (Fin d) F}

private theorem gap (h : ∀ i j, j ≤ i → X i j = 0) (k : ℕ) (i j : Fin d)
    (hk : j.val < i.val + k) : (X ^ k) i j = 0 := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply_ne]
    intro he; subst j; omega
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : j ≤ t
    · rw [h t j ht, mul_zero]
    · rw [ih i t (by omega), zero_mul]

theorem upper_nil (h : ∀ i j, j ≤ i → X i j = 0) : X ^ d = 0 := by
  ext i j
  exact gap h d i j (by omega)

variable [CharZero F]

theorem exp_entry (h : ∀ i j, j ≤ i → X i j = 0) (i j : Fin d) (hij : j.val ≤ i.val + 1) :
    IsNilpotent.exp X i j = (1 : Matrix (Fin d) (Fin d) F) i j + X i j := by
  have hz : X ^ (d + 2) = 0 := by rw [pow_add, upper_nil h, zero_mul]
  rw [IsNilpotent.exp_eq_sum hz, Matrix.sum_apply, add_comm d 2, Finset.sum_range_add]
  have hh (k : ℕ) : (((↑(2+k).factorial : ℚ)⁻¹) • (X ^ (2+k))) i j = 0 := by
    rw [Matrix.smul_apply, gap h (2+k) i j (by omega), smul_zero]
  simp [hh, Finset.sum_range_succ]

theorem exp_preserves (J : Matrix (Fin d) (Fin d) F)
    (h : Xᵀ * J + J * X = 0) (hn : X ^ d = 0) :
    (IsNilpotent.exp X)ᵀ * J * IsNilpotent.exp X = J := by
  have hs : Xᵀ * J = J * -X := by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left h
  have hp (k : ℕ) : (X ^ k)ᵀ * J = J * (-X) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.transpose_mul, Matrix.mul_assoc, hs, ← Matrix.mul_assoc,
        ih, Matrix.mul_assoc, pow_succ]
  have hn' : (-X) ^ d = 0 := by rw [neg_pow, hn, mul_zero]
  have he : (IsNilpotent.exp X)ᵀ * J = J * IsNilpotent.exp (-X) := by
    rw [IsNilpotent.exp_eq_sum hn, IsNilpotent.exp_eq_sum hn', Matrix.transpose_sum,
      Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hp]
  rw [he, Matrix.mul_assoc, IsNilpotent.exp_neg_mul_exp_self ⟨d,hn⟩, mul_one]

variable {b : Family} {n : ℕ}

private theorem exp_mem (M : Mat b n F) (hs : Mᵀ * gram b n F + gram b n F * M = 0)
    (hu : ∀ i j, j ≤ i → M i j = 0) : ∃ a : unipotent b n F, a.val.val.val = IsNilpotent.exp M := by
  have hn := upper_nil hu
  let g := (IsNilpotent.isUnit_exp (show IsNilpotent M from ⟨_,hn⟩)).unit
  have ht : (IsNilpotent.exp M).IsUpperTriangular := by
    intro i j hj
    change j < i at hj
    rw [exp_entry hu i j (Nat.le_succ_of_le hj.le), hu i j hj.le, Matrix.one_apply_ne hj.ne', add_zero]
  have hd (i : Index b n) : IsNilpotent.exp M i i = 1 := by
    rw [exp_entry hu i i (by omega), hu i i le_rfl, Matrix.one_apply_eq, add_zero]
  have hg : g ∈ points b n F := by
    unfold points
    refine ⟨?_, ?_⟩
    · exact exp_preserves _ hs hn
    · split
      · apply Units.ext
        change (IsNilpotent.exp M).det = 1
        rw [Matrix.det_of_isUpperTriangular ht]
        simp [hd]
      · exact Subgroup.mem_top _
  refine ⟨⟨⟨g,hg⟩,?_⟩,rfl⟩
  change (IsNilpotent.exp M).IsUpperTriangular ∧ ∀ i, IsNilpotent.exp M i i = 1
  exact ⟨ht, hd⟩

omit [CharZero F] in
theorem gram_sq (b : Family) (n : ℕ) (F : Type u) [Field F] :
    gram b n F * gram b n F = (if b = .sp then (-1 : F) else 1) • (1 : Mat b n F) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i.rev (Finset.mem_univ _)]
  · by_cases hij : j = i
    · subst j
      cases b with
      | oddSO => simp [gram]
      | sp =>
        have hv : i.val < 2*n := i.isLt
        by_cases hi : n ≤ i.val
        · have h' : ¬ n ≤ i.rev.val := by rw [Fin.val_rev]; change ¬ n ≤ 2*n-(i.val+1); omega
          simp [gram, hi, h', -Fin.val_rev]
        · have h' : n ≤ i.rev.val := by rw [Fin.val_rev]; change n ≤ 2*n-(i.val+1); omega
          simp [gram, hi, h', -Fin.val_rev]
    · simp [gram,hij, Ne.symm hij]
  · intro k _ hk
    simp [gram,hk]

omit [CharZero F] in
private theorem skew_transpose (M : Mat b n F) (h : Mᵀ * gram b n F = -(gram b n F * M)) :
    M * gram b n F + gram b n F * Mᵀ = 0 := by
  have e := congrArg (fun Z => gram b n F * Z * gram b n F) h
  rw [Matrix.mul_assoc, Matrix.mul_assoc, gram_sq, Matrix.mul_smul, mul_one,
    Matrix.mul_smul, mul_neg, ← Matrix.mul_assoc (gram b n F) (gram b n F), gram_sq,
    Matrix.smul_mul, one_mul, neg_mul, Matrix.smul_mul] at e
  cases b <;> simp at e
  · rw [← e, neg_add_cancel]
  · rw [e, add_neg_cancel]

omit [CharZero F] in
theorem opposite_skew (c : Fin n → F) :
    let Y := ∑ i : Fin n, c i • negativeSimple b F i
    Yᵀ * gram b n F + gram b n F * Y = 0 := by
  dsimp only
  rw [Matrix.transpose_sum, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [negativeSimple, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul,
    Matrix.mul_smul, ← smul_add, skew_transpose _ (rootVector_skew b F i), smul_zero]

omit [CharZero F] in
private theorem opposite_nil (c : Fin n → F) :
    (∑ i : Fin n, c i • negativeSimple b F i) ^ size b n = 0 := by
  apply Matrix.transpose_injective
  rw [Matrix.transpose_pow, Matrix.transpose_zero, Matrix.transpose_sum]
  apply upper_nil
  intro j k hkj
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hz (r s : Index b n) (h : r < s) : (Matrix.single r s (1 : F)) j k = 0 := by
    apply Matrix.single_apply_of_ne
    rintro ⟨rfl,rfl⟩
    exact h.not_ge hkj
  have hlt : row b i < nextCol b i := Nat.lt_succ_self _
  simp only [negativeSimple, Matrix.transpose_smul, Matrix.transpose_transpose,
    Matrix.smul_apply, rootVector]
  split_ifs <;> simp [hz _ _ hlt, hz _ _ (Fin.rev_lt_rev.mpr hlt)]

omit [CharZero F] in
private theorem reflected (M : Mat b n F) (hs : Mᵀ * gram b n F + gram b n F * M = 0)
    (i : Fin n) (h : ¬ (b = .sp ∧ i.val + 1 = n)) :
    M (nextCol b i).rev (row b i).rev = -M (row b i) (nextCol b i) := by
  have e := Matrix.ext_iff.mpr hs (nextCol b i) (row b i).rev
  rw [Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single_of_mem (row b i) (Finset.mem_univ _),
    Matrix.mul_apply, Finset.sum_eq_single_of_mem (nextCol b i).rev (Finset.mem_univ _),
    Matrix.transpose_apply, Matrix.zero_apply] at e
  · have h₁ : ¬ n ≤ (row b i).val := Nat.not_le_of_lt i.isLt
    have h₂ : ¬ (b = .sp ∧ n ≤ (nextCol b i).val) := by
      rintro ⟨hb,hn⟩
      change n ≤ i.val + 1 at hn
      exact h ⟨hb, by omega⟩
    simp only [gram, Matrix.of_apply, ite_true, h₁, and_false, ite_false, h₂, mul_one, one_mul] at e
    exact eq_neg_of_add_eq_zero_right e
  · intro k _ hk
    simp [gram, hk]
  · intro k _ hk
    simp [gram, Ne.symm hk]

private theorem paired (M : Mat b n F) (hs : Mᵀ * gram b n F + gram b n F * M = 0)
    (i : Fin n) (ht : simpleTrace b F i =
      if i.val + 1 < n then 2 else if b = .sp then 1 else 4) :
    Matrix.trace (M * ((simpleTrace b F i)⁻¹ • negativeSimple b F i)) =
      M (row b i) (nextCol b i) := by
  rw [ht, negativeSimple, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, rootVector, Matrix.transpose_sub]
  by_cases h : b = .sp ∧ i.val + 1 = n
  · simp [h, Matrix.trace_mul_single]
  · rw [ite_eq_right h, Matrix.transpose_single, Matrix.transpose_single, Matrix.mul_sub,
      Matrix.trace_sub, Matrix.trace_mul_single, Matrix.trace_mul_single, reflected M hs i h]
    by_cases hlt : i.val + 1 < n
    · simp [hlt, hlt.ne]
      field_simp
      ring
    · have hi : i.val + 1 = n := by omega
      have hb : b = .oddSO := by cases b <;> simp_all
      simp [hi, hb]
      field_simp
      ring

end Pinned

open Pinned

/-- The pinned Whittaker function on exponentials is the trace character for a rational
conjugate of the opposite sum. -/
theorem splitPinned : SplitPinnedStatement.{u} := by
  intro F _ _ b n
  obtain ⟨htr,g,hg,_,hconj⟩ := splitRegular F b n
  refine ⟨g, hg, ?_⟩
  dsimp only
  rw [hconj]
  refine ⟨opposite_skew _, opposite_nil _, ?_⟩
  intro X hs hu
  have ht : Matrix.trace (X * ∑ i : Fin n, (simpleTrace b F i)⁻¹ • negativeSimple b F i) =
      ∑ i : Fin n, X (row b i) (nextCol b i) := by
    rw [Matrix.mul_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun i _ => paired X hs i (htr i)
  obtain ⟨a,ha⟩ := exp_mem X hs hu
  refine ⟨upper_nil hu, ht, a, ha, ?_⟩
  intro ψ
  rw [whittaker_val b ψ a, ht]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlt : row b i < nextCol b i := Nat.lt_succ_self _
  rw [ha, exp_entry hu _ _ le_rfl, Matrix.one_apply_ne hlt.ne, zero_add]

end Langlands.Endoscopy.SplitBC
