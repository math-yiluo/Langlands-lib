import Langlands.Endoscopy.Classical.SplitBCStatement
import Mathlib.Tactic.Module

/-! # Pinned root matrices for split symplectic and odd special orthogonal groups -/

noncomputable section
namespace Langlands.Endoscopy.SplitBC

open scoped _root_.Matrix
universe u
variable {n : ℕ} (b : Family) (F : Type u) [Field F] (i : Fin n)

private theorem row_lt_next : row b i < nextCol b i :=
  Nat.lt_succ_self _

private theorem row_lt_rev : row b i < (row b i).rev := by
  rw [Fin.lt_def, Fin.val_rev]
  cases b <;> simp only [row, size] <;> omega

private theorem rev_row_eq_next : (row b i).rev = nextCol b i ↔
    b = .sp ∧ i.val + 1 = n := by
  rw [Fin.ext_iff, Fin.val_rev]
  cases b <;> simp [row, nextCol, size] <;> omega

private theorem next_fixed : nextCol b i = (nextCol b i).rev ↔
    b = .oddSO ∧ i.val + 1 = n := by
  rw [Fin.ext_iff, Fin.val_rev]
  cases b <;> simp [nextCol, size] <;> omega

/-- Only the short simple root in type B has a nonzero square. -/
theorem rootVector_sq :
    rootVector b F i * rootVector b F i =
      if b = .oddSO ∧ i.val + 1 = n then -Matrix.single (row b i) (row b i).rev 1
      else 0 := by
  have h₁ := (row_lt_next b i).ne'
  have h₂ := (row_lt_rev b i).ne'
  have h₃ := (Fin.rev_lt_rev.mpr (row_lt_next b i)).ne'
  by_cases hs : b = .sp ∧ i.val + 1 = n
  · simp [rootVector, hs, h₁]
  by_cases ho : b = .oddSO ∧ i.val + 1 = n
  · have hm := (next_fixed b i).mpr ho
    rw [← hm] at h₃
    simp [rootVector, ho, sub_mul, mul_sub, ← hm, h₁, h₂, h₃]
  · have hm := mt (next_fixed b i).mp ho
    simp [rootVector, hs, ho, sub_mul, mul_sub, h₁, h₂, h₃, hm]

theorem rootVector_cube :
    rootVector b F i * (rootVector b F i * rootVector b F i) = 0 := by
  rw [rootVector_sq]
  split
  · simp [rootVector, sub_mul, (row_lt_next b i).ne', (row_lt_rev b i).ne',
      ite_mul]
  · exact mul_zero _

variable {F}

/-- The quadratic expansion, equal to the truncated exponential in characteristic zero. -/
theorem rootMatrix_expansion (x : F) :
    rootMatrix b i x = 1 + x • rootVector b F i +
      (x ^ 2 / 2) • (rootVector b F i * rootVector b F i) := by
  rw [rootVector_sq, rootMatrix]
  split <;> simp [smul_eq_mul, sub_eq_add_neg]

theorem rootMatrix_zero : rootMatrix b i (0 : F) = 1 := by
  simp [rootMatrix_expansion]

theorem rootMatrix_add [CharZero F] (x y : F) :
    rootMatrix b i (x + y) = rootMatrix b i x * rootMatrix b i y := by
  simp only [rootMatrix_expansion, add_mul, mul_add, one_mul, mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, rootVector_cube, mul_zero,
    smul_zero, add_zero]
  module

variable (F)

private theorem single_mul_gram (r c : Index b n) :
    Matrix.single c r 1 * gram b n F =
      Matrix.single c r.rev (if b = .sp ∧ n ≤ r.val then -1 else 1) := by
  ext j k
  by_cases hj : j = c
  · subst j
    simp [gram, Matrix.single_apply, eq_comm]
  · simp [hj, Ne.symm hj]

private theorem gram_mul_single (r c : Index b n) :
    gram b n F * Matrix.single r c 1 =
      Matrix.single r.rev c (if b = .sp ∧ n ≤ r.rev.val then -1 else 1) := by
  ext j k
  by_cases hk : k = c
  · subst k
    by_cases h : r = j.rev
    · subst r
      simp [gram]
    · simp [gram, Fin.rev_eq_iff, h]
  · simp [hk, Ne.symm hk]

/-- The simple root vector is skew for the chosen form. -/
theorem rootVector_skew :
    (rootVector b F i)ᵀ * gram b n F = -(gram b n F * rootVector b F i) := by
  have hr : ¬ n ≤ (row b i).val := not_le.mpr i.isLt
  have hrr : n ≤ (row b i).rev.val := by
    rw [Fin.val_rev]
    cases b <;> simp only [size, row] <;> omega
  by_cases h : b = .sp ∧ i.val + 1 = n
  · simp only [rootVector, ite_eq_left h, sub_zero, Matrix.transpose_single,
      single_mul_gram, gram_mul_single, hr, hrr, and_false, ite_false, ite_eq_left h.1,
      and_true, ← Matrix.single_neg, neg_neg]
    rw [(rev_row_eq_next b i).mpr h]
  · have hc : ¬ (b = .sp ∧ n ≤ (nextCol b i).val) := by
      simp only [nextCol]
      grind
    have hcr : (b = .sp ∧ n ≤ (nextCol b i).rev.val) ↔ b = .sp := by
      refine ⟨And.left, fun hb => ⟨hb, ?_⟩⟩
      rw [Fin.val_rev, hb]
      simp only [size, nextCol]
      grind
    simp only [rootVector, ite_eq_right h, Matrix.transpose_sub, Matrix.transpose_single,
      sub_mul, mul_sub, single_mul_gram, gram_mul_single, Fin.rev_rev, hr, hrr,
      hc, hcr, and_false, and_true, ite_false, neg_sub]

variable {F}

/-- Moving the Gram matrix past the transpose negates the parameter. -/
theorem rootMatrix_transpose_gram (x : F) :
    (rootMatrix b i x)ᵀ * gram b n F = gram b n F * rootMatrix b i (-x) := by
  have hs := rootVector_skew b F i
  have hsq : (rootVector b F i * rootVector b F i)ᵀ * gram b n F =
      gram b n F * (rootVector b F i * rootVector b F i) := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, hs, mul_neg, ← Matrix.mul_assoc, hs,
      neg_mul, neg_neg, Matrix.mul_assoc]
  simp only [rootMatrix_expansion, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_smul, add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul,
    Matrix.mul_smul, hs, hsq, neg_sq, neg_smul, smul_neg, mul_neg]

theorem rootMatrix_isometry [CharZero F] (x : F) :
    (rootMatrix b i x)ᵀ * gram b n F * rootMatrix b i x = gram b n F := by
  rw [rootMatrix_transpose_gram, Matrix.mul_assoc, ← rootMatrix_add, neg_add_cancel,
    rootMatrix_zero, mul_one]

private theorem on_or_below (x : F) {j k : Index b n} (hk : k ≤ j) :
    rootMatrix b i x j k = (1 : Mat b n F) j k := by
  have hz : ∀ {r c : Index b n}, r < c → ∀ a : F, Matrix.single r c a j k = 0 := by
    intro r c h a
    apply Matrix.single_apply_of_ne
    rintro ⟨rfl, rfl⟩
    exact h.not_ge hk
  unfold rootMatrix rootVector
  split_ifs <;> simp [hz (row_lt_next b i), hz (Fin.rev_lt_rev.mpr (row_lt_next b i)),
    hz (row_lt_rev b i)]

theorem rootMatrix_unitriangular (x : F) :
    (rootMatrix b i x).IsUpperTriangular ∧ ∀ j, rootMatrix b i x j j = 1 := by
  constructor
  · intro j k h
    change k < j at h
    rw [on_or_below b i x h.le, Matrix.one_apply_ne h.ne']
  · intro j
    rw [on_or_below b i x le_rfl, Matrix.one_apply_eq]

theorem rootMatrix_det (x : F) : (rootMatrix b i x).det = 1 := by
  obtain ⟨ht, hd⟩ := rootMatrix_unitriangular b i x
  rw [Matrix.det_of_isUpperTriangular ht]
  simp [hd]

/-- The parameter can be read off even on the two end roots. -/
theorem rootMatrix_own_entry (x : F) :
    rootMatrix b i x (row b i) (nextCol b i) = x := by
  by_cases h : b = .sp ∧ i.val + 1 = n
  · simp [rootMatrix, rootVector, h, (row_lt_next b i).ne]
  · have hn := mt (rev_row_eq_next b i).mp h
    rw [rootMatrix]
    split <;> simp [rootVector, h, (row_lt_next b i).ne, hn]

theorem rootMatrix_injective : Function.Injective (rootMatrix (F := F) b i) := by
  intro x y h
  simpa only [rootMatrix_own_entry] using
    congrArg (fun A : Mat b n F => A (row b i) (nextCol b i)) h

theorem rootLaws [CharZero F] : RootLaws b F i := by
  refine ⟨rootMatrix_zero b i, rootMatrix_add b i, ?_⟩
  intro x g hg
  constructor
  · unfold points
    refine ⟨?_, ?_⟩
    · change g.valᵀ * gram b n F * g.val = gram b n F
      rw [hg, rootMatrix_isometry]
    · split
      · apply Units.ext
        change g.val.det = 1
        rw [hg, rootMatrix_det]
      · exact Subgroup.mem_top _
  · change g.val.IsUpperTriangular ∧ ∀ j, g.val j j = 1
    rw [hg]
    exact rootMatrix_unitriangular b i x

/-- Pinned additive root subgroups of the split symplectic and odd special orthogonal groups. -/
theorem root : RootStatement.{u} := by
  intro K _ _ family rank j
  exact ⟨rootLaws family j, rootMatrix_injective family j,
    fun x => ⟨rootMatrix_isometry family j x, rootMatrix_det family j x⟩⟩

end Langlands.Endoscopy.SplitBC
