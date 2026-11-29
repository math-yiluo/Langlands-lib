import Langlands.HarmonicAnalysis.UnitConjugation.KernelFlagCommutator
import Langlands.HarmonicAnalysis.UnitConjugation.TraceFormPairing

/-! # The parabolic algebra and strict subspace of a kernel flag -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Finset

universe u v

section Flag

variable (F : Type u) [Field F] {A : Type v} [Ring A] [Algebra F A]

/-- Elements acting on the right preserve all the left kernels of powers of `x`. -/
def kernelFlagAlgebra (x : A) : Subalgebra F A where
  carrier := {y | ∀ k (v : A), v * x ^ k = 0 → (v * y) * x ^ k = 0}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {y z} hy hz k v hv := by
    rw [mul_add, add_mul, hy k v hv, hz k v hv, zero_add]
  mul_mem' {y z} hy hz k v hv := by
    rw [← mul_assoc]
    exact hz k (v * y) (hy k v hv)
  algebraMap_mem' r k v hv := by
    rw [← Algebra.commutes r v, mul_assoc, hv, mul_zero]

/-- Elements acting on the right lower the kernel flag by one step. -/
def kernelFlagStrict (x : A) : Submodule F A where
  carrier := {y | ∀ k (v : A), v * x ^ (k + 1) = 0 → (v * y) * x ^ k = 0}
  zero_mem' := by simp
  add_mem' {y z} hy hz k v hv := by
    rw [mul_add, add_mul, hy k v hv, hz k v hv, zero_add]
  smul_mem' r y hy k v hv := by
    rw [mul_smul_comm, smul_mul_assoc, hy k v hv, smul_zero]

theorem mem_kernelFlagAlgebra_iff {x y : A} :
    y ∈ kernelFlagAlgebra F x ↔ ∀ k (v : A), v * x ^ k = 0 → (v * y) * x ^ k = 0 :=
  Iff.rfl

theorem mem_kernelFlagStrict_iff {x y : A} :
    y ∈ kernelFlagStrict F x ↔
      ∀ k (v : A), v * x ^ (k + 1) = 0 → (v * y) * x ^ k = 0 :=
  Iff.rfl

theorem mem_kernelFlagStrict_self (x : A) : x ∈ kernelFlagStrict F x := by
  intro k v hv
  rwa [mul_assoc, ← pow_succ']

theorem kernelFlagStrict_le_kernelFlagAlgebra (x : A) :
    kernelFlagStrict F x ≤ (kernelFlagAlgebra F x).toSubmodule := by
  intro y hy k v hv
  exact hy k v (by rw [pow_succ, ← mul_assoc, hv, zero_mul])

theorem kernelFlagStrict.mul_left {x y z : A} (hy : y ∈ kernelFlagAlgebra F x)
    (hz : z ∈ kernelFlagStrict F x) : y * z ∈ kernelFlagStrict F x := by
  intro k v hv
  rw [← mul_assoc]
  exact hz k (v * y) (hy (k + 1) v hv)

theorem kernelFlagStrict.mul_right {x y z : A} (hy : y ∈ kernelFlagStrict F x)
    (hz : z ∈ kernelFlagAlgebra F x) : y * z ∈ kernelFlagStrict F x := by
  intro k v hv
  rw [← mul_assoc]
  exact hz k (v * y) (hy k v hv)

theorem isClosed_kernelFlagAlgebra [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] (x : A) :
    IsClosed (kernelFlagAlgebra F x : Set A) := by
  have he : (kernelFlagAlgebra F x : Set A) =
      ⋂ k : ℕ, ⋂ v : A, ⋂ (_ : v * x ^ k = 0), {y : A | (v * y) * x ^ k = 0} := by
    ext y
    simp [mem_kernelFlagAlgebra_iff]
  rw [he]
  exact isClosed_iInter fun k => isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_const.mul continuous_id).mul continuous_const) continuous_const

theorem isClosed_kernelFlagStrict [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] (x : A) :
    IsClosed (kernelFlagStrict F x : Set A) := by
  have he : (kernelFlagStrict F x : Set A) =
      ⋂ k : ℕ, ⋂ v : A, ⋂ (_ : v * x ^ (k + 1) = 0), {y : A | (v * y) * x ^ k = 0} := by
    ext y
    simp [mem_kernelFlagStrict_iff]
  rw [he]
  exact isClosed_iInter fun k => isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_const.mul continuous_id).mul continuous_const) continuous_const

private theorem flagShift_iff_blocks {x : A} {m : ℕ} {e : ℕ → A}
    (h : IsKernelFlagSplitting x m e) (d : ℕ) (y : A) :
    (∀ k (v : A), v * x ^ (k + d) = 0 → (v * y) * x ^ k = 0) ↔
      ∀ i j, i < j + d → e i * y * e j = 0 := by
  constructor
  · intro hy i j hij
    have hi : e i * x ^ (j + d) = 0 :=
      (h.flag (j + d) _).mpr (mul_sum_range_of_lt h.idem h.orth hij)
    have hj := (h.flag j _).mp (hy j (e i) hi)
    calc
      e i * y * e j = ((e i * y) * ∑ l ∈ range j, e l) * e j := by rw [hj]
      _ = 0 := by rw [mul_assoc, sum_range_mul_of_le h.orth le_rfl, mul_zero]
  · intro hb k v hv
    have hv' := (h.flag (k + d) v).mp hv
    have hz (j : ℕ) (hj : k ≤ j) : v * y * e j = 0 := by
      calc
        _ = (v * ∑ i ∈ range (k + d), e i) * y * e j := by rw [hv']
        _ = ∑ i ∈ range (k + d), v * (e i * y * e j) := by simp only [mul_sum, sum_mul, mul_assoc]
        _ = _ := sum_eq_zero fun i hi => by rw [hb i j (by have := mem_range.mp hi; omega), mul_zero]
    apply (h.flag k _).mpr
    calc
      _ = ((v * y) * ∑ i ∈ range m, e i) * ∑ j ∈ range k, e j := by
        rw [h.sum_eq_one, mul_one]
      _ = ∑ i ∈ range m, ((v * y) * e i) * ∑ j ∈ range k, e j := by
        rw [mul_sum (s := range m), sum_mul]
      _ = ∑ i ∈ range m, (v * y) * e i := by
        apply sum_congr rfl
        intro i _
        by_cases hi : i < k
        · rw [mul_assoc, mul_sum_range_of_lt h.idem h.orth hi]
        · rw [hz i (le_of_not_gt hi), zero_mul]
      _ = _ := by rw [← mul_sum, h.sum_eq_one, mul_one]

theorem mem_kernelFlagAlgebra_iff_blocks {x y : A} {m : ℕ} {e : ℕ → A}
    (h : IsKernelFlagSplitting x m e) :
    y ∈ kernelFlagAlgebra F x ↔ ∀ i j, i < j → e i * y * e j = 0 := by
  simpa only [mem_kernelFlagAlgebra_iff, add_zero] using flagShift_iff_blocks h 0 y

theorem mem_kernelFlagStrict_iff_blocks {x y : A} {m : ℕ} {e : ℕ → A}
    (h : IsKernelFlagSplitting x m e) :
    y ∈ kernelFlagStrict F x ↔ ∀ i j, i ≤ j → e i * y * e j = 0 := by
  simpa only [mem_kernelFlagStrict_iff, Nat.lt_succ_iff] using flagShift_iff_blocks h 1 y

theorem mem_kernelFlagAlgebra_of_commutator_mem_strict {x y : A}
    (h : x * y - y * x ∈ kernelFlagStrict F x) : y ∈ kernelFlagAlgebra F x := by
  change ∀ k v, v * x ^ k = 0 → (v * y) * x ^ k = 0
  intro k
  induction k with
  | zero =>
    intro v hv
    simp only [pow_zero, mul_one] at hv ⊢
    rw [hv, zero_mul]
  | succ k ih =>
    intro v hv
    have h₁ := ih (v * x) (by rwa [mul_assoc, ← pow_succ'])
    have h₂ := (mem_kernelFlagStrict_iff F).mp h k v hv
    rw [mul_sub, sub_mul, sub_eq_zero] at h₂
    calc
      _ = (v * (y * x)) * x ^ k := by rw [pow_succ', ← mul_assoc, mul_assoc v y]
      _ = (v * (x * y)) * x ^ k := h₂.symm
      _ = 0 := by rwa [← mul_assoc v x]

theorem exists_kernelFlagAlgebra_commutator_eq [CharZero F] [FiniteDimensional F A]
    [IsSemisimpleRing A] {x w : A} {m : ℕ} {e : ℕ → A} (h : IsKernelFlagSplitting x m e)
    (hw : w ∈ kernelFlagStrict F x) :
    ∃ y : kernelFlagAlgebra F x, x * y.val - y.val * x = w := by
  obtain ⟨y, hy⟩ := h.exists_commutator_eq (F := F) ((mem_kernelFlagStrict_iff_blocks F h).mp hw)
  exact ⟨⟨y, mem_kernelFlagAlgebra_of_commutator_mem_strict F (hy.symm ▸ hw)⟩, hy⟩

open Langlands.Algebra (regularTrace regularTrace_mul_comm) in
/-- The strict kernel-flag subspace is the trace orthogonal of the flag algebra. -/
theorem kernelFlagStrict_eq_traceOrthogonal [CharZero F] [FiniteDimensional F A]
    [IsSemisimpleRing A] {x : A} {m : ℕ} {e : ℕ → A} (h : IsKernelFlagSplitting x m e) :
    kernelFlagStrict F x = (traceFormPairing F A).orthogonal (kernelFlagAlgebra F x).toSubmodule := by
  ext y
  rw [mem_kernelFlagStrict_iff_blocks F h, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro hy z hz
    have hzb := (mem_kernelFlagAlgebra_iff_blocks F h).mp hz
    rw [traceFormPairing_comm z y, traceFormPairing_apply]
    change regularTrace F A (y * z) = 0
    rw [h.regularTrace_eq_sum (y * z)]
    apply sum_eq_zero
    intro i _
    have hDiag : e i * (y * z) * e i = 0 := by
      calc
        _ = (e i * y) * (∑ j ∈ range m, e j) * (z * e i) := by
          rw [h.sum_eq_one, mul_one]
          simp only [mul_assoc]
        _ = ∑ j ∈ range m, (e i * y * e j) * (z * e i) := by rw [mul_sum, sum_mul]
        _ = _ := by
          apply sum_eq_zero
          intro j _
          rcases le_or_gt i j with hij | hji
          · rw [hy i j hij, zero_mul]
          · rw [mul_assoc (e i * y), ← mul_assoc (e j), hzb j i hji, mul_zero]
    rw [hDiag, map_zero]
  · intro hy i j hij
    apply traceFormPairing_separatingLeft (F := F)
    intro a
    have hz : e j * a * e i ∈ kernelFlagAlgebra F x := by
      apply (mem_kernelFlagAlgebra_iff_blocks F h).mpr
      intro k l hkl
      by_cases hk : k = j
      · have hl : i ≠ l := by omega
        rw [mul_assoc, mul_assoc, mul_assoc, h.orth i l hl, mul_zero, mul_zero, mul_zero]
      · rw [← mul_assoc, ← mul_assoc, h.orth k j hk, zero_mul, zero_mul, zero_mul]
    have hp : traceFormPairing F A (e j * a * e i) y = 0 := hy (e j * a * e i) hz
    rw [traceFormPairing_apply] at hp ⊢
    change regularTrace F A ((e i * y * e j) * a) = 0
    change regularTrace F A ((e j * a * e i) * y) = 0 at hp
    calc
      _ = regularTrace F A ((e i * y) * (e j * a)) := by rw [mul_assoc]
      _ = regularTrace F A ((e j * a) * (e i * y)) := regularTrace_mul_comm F A _ _
      _ = 0 := by rwa [← mul_assoc]

end Flag

/-- For a split kernel flag the strict part is the trace orthogonal of the flag
algebra, and the commutator of the nilpotent with the flag algebra fills it. -/
def KernelFlagParabolicStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (A : Type v) [Ring A] [Algebra F A]
    [FiniteDimensional F A] [IsSemisimpleRing A] (x : A) (m : ℕ) (e : ℕ → A),
    IsKernelFlagSplitting x m e →
      kernelFlagStrict F x = (traceFormPairing F A).orthogonal (kernelFlagAlgebra F x).toSubmodule ∧
        ∀ w ∈ kernelFlagStrict F x,
          ∃ y : kernelFlagAlgebra F x, x * y.val - y.val * x = w

theorem kernelFlagParabolic : KernelFlagParabolicStatement.{u, v} := by
  intro F _ _ A _ _ _ _ x m e h
  exact ⟨kernelFlagStrict_eq_traceOrthogonal F h, fun _ => exists_kernelFlagAlgebra_commutator_eq F h⟩

end Langlands.HarmonicAnalysis.UnitConjugation
