import Langlands.Endoscopy.Classical.SplitBCSingleCut
import Langlands.Endoscopy.Classical.SplitBCRootProof

/-! # Separating points for the single isotropic subspace stabilizers in types B and C -/

noncomputable section
set_option maxHeartbeats 1000000
open scoped _root_.Matrix Langlands.PadicField.CanonicalLocalField
namespace Langlands.Endoscopy.SplitBC
open EvenOrthogonal.Cuts LeviBlocks
universe u
variable (b : Family) {n : ℕ} (F : Type u) [Field F] (i : Fin n)

theorem gram_mul_gram : gram b n F * gram b n F =
    if b = .sp then -(1 : Mat b n F) else 1 := by
  ext r c
  rw [Matrix.mul_apply, Finset.sum_eq_single r.rev]
  · by_cases h : r = c
    · subst c
      cases b
      · have hr : n ≤ size .sp n - (r.val + 1) ↔ ¬ n ≤ r.val := by
          have := r.isLt
          simp only [size] at *
          omega
        by_cases h : n ≤ r.val <;> simp [gram, hr, h]
      · simp [gram]
    · cases b <;> simp [gram, Ne.symm h, h]
  · intro k _ hk
    simp [gram, hk]
  · simp

variable {F} [CharZero F]

/-- The transpose of the pinned root element, with explicit inverse. -/
def lowerRootGL (x : F) : GeneralLinear (size b n) F where
  val := (rootMatrix b i x)ᵀ
  inv := (rootMatrix b i (-x))ᵀ
  val_inv := by rw [← Matrix.transpose_mul, ← rootMatrix_add, neg_add_cancel,
    rootMatrix_zero, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, ← rootMatrix_add, add_neg_cancel,
    rootMatrix_zero, Matrix.transpose_one]

theorem lowerRoot_mem (x : F) : lowerRootGL b i x ∈ points b n F := by
  unfold points
  refine ⟨?_, ?_⟩
  · change ((rootMatrix b i x)ᵀ)ᵀ * gram b n F * (rootMatrix b i x)ᵀ = gram b n F
    have h : IsUnit (gram b n F) := by rw [← coe_gramUnit]; exact Units.isUnit _
    apply h.mul_right_cancel
    rw [Matrix.transpose_transpose, Matrix.mul_assoc, rootMatrix_transpose_gram,
      ← Matrix.mul_assoc, Matrix.mul_assoc _ (gram b n F) (gram b n F), gram_mul_gram]
    split <;> simp [← rootMatrix_add, rootMatrix_zero]
  · split
    · apply Units.ext
      change (rootMatrix b i x)ᵀ.det = 1
      rw [Matrix.det_transpose, rootMatrix_det]
    · exact Subgroup.mem_top _

omit [CharZero F] in
/-- A cut different from the simple root index sees no entry below the cut. -/
theorem lowerRoot_off_cut (x : F) {j : Fin n} (h : i ≠ j)
    (r c : Index b n) (hr : j.val + 1 ≤ r.val) (hc : c.val < j.val + 1) :
    (rootMatrix b i x)ᵀ r c = 0 := by
  have hcr : c ≠ r := by intro e; subst r; omega
  have h₁ (y : F) : Matrix.single (row b i) (nextCol b i) y c r = 0 := by
    apply Matrix.single_apply_of_ne
    rintro ⟨rfl, rfl⟩
    simp only [row, nextCol] at hr hc
    omega
  have h₂ (y : F) : Matrix.single (nextCol b i).rev (row b i).rev y c r = 0 := by
    apply Matrix.single_apply_of_ne
    rintro ⟨rfl, rfl⟩
    cases b <;> simp only [Fin.val_rev, size, row, nextCol] at hr hc <;> omega
  have h₃ (hl : i.val + 1 = n) (y : F) :
      Matrix.single (row b i) (row b i).rev y c r = 0 := by
    apply Matrix.single_apply_of_ne
    rintro ⟨rfl, rfl⟩
    simp only [row] at hc
    omega
  rw [Matrix.transpose_apply, rootMatrix, rootVector]
  split_ifs with ht hu hu <;> simp [*]

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p)
attribute [local instance] padic_charZero
local notation "𝕂" => K.Carrier

/-- The simple negative root at `i` preserves exactly the other initial isotropic spaces. -/
def separatingPoint (b : Family) (i : Fin n) : points b n 𝕂 :=
  ⟨lowerRootGL b i (1 : 𝕂), lowerRoot_mem b i 1⟩

theorem separatingPoint_mem (b : Family) (i j : Fin n) :
    separatingPoint K b i ∈ (standardParabolic (b := b) K (single j)).P ↔ i ≠ j := by
  rw [singleLevi_flag, flag_map_eq_iff, flag_map_le_iff, flag_map_le_iff]
  constructor
  · rintro ⟨h, _⟩ rfl
    have e := h (nextCol b i) (row b i) le_rfl (Nat.lt_succ_self _)
    change rootMatrix b i (1 : 𝕂) (row b i) (nextCol b i) = 0 at e
    rw [rootMatrix_own_entry] at e
    exact one_ne_zero e
  · intro h
    exact ⟨lowerRoot_off_cut b i (1 : 𝕂) h, lowerRoot_off_cut b i (-1 : 𝕂) h⟩

theorem single_separate (b : Family) (i : Fin n) :
    ∃ g : points b n 𝕂, ∀ j : Fin n,
      g ∈ (standardParabolic (b := b) K (single j)).P ↔ i ≠ j :=
  ⟨separatingPoint K b i, separatingPoint_mem K b i⟩

end Langlands.Endoscopy.SplitBC
