import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basis

/-! # The positive root algebra of a rank-one matrix grading -/

set_option autoImplicit false

namespace Langlands.Algebra.RankOneMatrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι ℂ

/-- The diagonal weights on the two isotropic coordinates and their complement. -/
def weight (a b i : ι) : ℤ := if i = a then 1 else if i = b then -1 else 0

omit [Fintype ι] in
@[simp] theorem weight_left (a b : ι) : weight a b a = 1 := by simp [weight]

omit [Fintype ι] in
@[simp] theorem weight_right {a b : ι} (hab : a ≠ b) : weight a b b = -1 := by
  simp [weight, hab.symm]

omit [Fintype ι] in
theorem weight_le_zero {a b i : ι} (hi : i ≠ a) : weight a b i ≤ 0 := by
  simp only [weight, ite_eq_right hi]
  split <;> decide

omit [Fintype ι] in
theorem zero_le_weight {a b i : ι} (hi : i ≠ b) : 0 ≤ weight a b i := by
  simp only [weight, ite_eq_right hi]
  split <;> decide

omit [Fintype ι] in
theorem weight_le_one (a b i : ι) : weight a b i ≤ 1 := by
  unfold weight
  split_ifs <;> decide

omit [Fintype ι] in
theorem neg_one_le_weight (a b i : ι) : -1 ≤ weight a b i := by
  unfold weight
  split_ifs <;> decide

/-- The diagonal element with eigenvalue `1` at `a`, `-1` at `b` when `a ≠ b`, and
zero on the other coordinates. -/
def splitElement (a b : ι) : Mat := Matrix.diagonal (fun i => (weight a b i : ℂ))

theorem lie_splitElement_apply (a b : ι) (X : Mat) (i j : ι) :
    ⁅splitElement a b, X⁆ i j = ((weight a b i - weight a b j : ℤ) : ℂ) * X i j := by
  rw [Ring.lie_def, Matrix.sub_apply, splitElement, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Int.cast_sub, sub_mul, mul_comm (weight a b j : ℂ)]

theorem lie_splitElement_single (a b i j : ι) (c : ℂ) :
    ⁅splitElement a b, Matrix.single i j c⁆ =
      ((weight a b i - weight a b j : ℤ) : ℂ) • Matrix.single i j c := by
  ext r s
  rw [lie_splitElement_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  by_cases h : r = i ∧ s = j
  · obtain ⟨rfl, rfl⟩ := h
    rfl
  · have h' : ¬ (i = r ∧ j = s) := fun h₁ => h ⟨h₁.1.symm, h₁.2.symm⟩
    simp [h']

/-- The sum of the positive root spaces for the rank-one grading. -/
def positive (a b : ι) : LieSubalgebra ℂ Mat where
  carrier := {X | ∀ i j, weight a b i ≤ weight a b j → X i j = 0}
  zero_mem' := by simp
  add_mem' {X Y} hX hY i j h := by simp [hX i j h, hY i j h]
  smul_mem' c X hX i j h := by simp [hX i j h]
  lie_mem' {X Y} hX hY i j h := by
    rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    have hmul {U V : Mat}
        (hU : ∀ i j, weight a b i ≤ weight a b j → U i j = 0)
        (hV : ∀ i j, weight a b i ≤ weight a b j → V i j = 0) :
        ∑ k, U i k * V k j = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      by_cases hik : weight a b i ≤ weight a b k
      · rw [hU i k hik, zero_mul]
      · rw [hV k j (le_trans (le_of_not_ge hik) h), mul_zero]
    rw [hmul hX hY, hmul hY hX, sub_zero]

theorem mem_positive {a b : ι} {X : Mat} :
    X ∈ positive a b ↔ ∀ i j, weight a b i ≤ weight a b j → X i j = 0 :=
  Iff.rfl

theorem single_mem_positive {a b i j : ι} (h : weight a b j < weight a b i) (c : ℂ) :
    Matrix.single i j c ∈ positive a b := by
  intro r s hrs
  rw [Matrix.single_apply]
  have hne : ¬ (i = r ∧ j = s) := by
    rintro ⟨rfl, rfl⟩
    exact (not_le_of_gt h) hrs
  simp [hne]

/-- The matrix unit on the degree-two root space. -/
def centralRoot {a b : ι} (hab : a ≠ b) : positive a b :=
  ⟨Matrix.single a b 1, single_mem_positive (by simp [hab]) _⟩

theorem lie_splitElement_centralRoot {a b : ι} (hab : a ≠ b) :
    ⁅splitElement a b, (centralRoot hab : Mat)⁆ = (2 : ℂ) • (centralRoot hab : Mat) := by
  change ⁅splitElement a b, Matrix.single a b (1 : ℂ)⁆ = _
  rw [lie_splitElement_single, weight_left, weight_right hab]
  congr 1

private theorem mul_eq_zero_of_ne_entry {a b : ι} {X Y : Mat}
    (hX : X ∈ positive a b) (hY : Y ∈ positive a b)
    {i j : ι} (hij : i ≠ a ∨ j ≠ b) : (X * Y) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : weight a b i ≤ weight a b k
  · rw [mem_positive.mp hX i k hik, zero_mul]
  by_cases hkj : weight a b k ≤ weight a b j
  · rw [mem_positive.mp hY k j hkj, mul_zero]
  obtain hi | hj := hij
  · have := weight_le_zero (b := b) hi
    have := neg_one_le_weight a b j
    omega
  · have := zero_le_weight (a := a) hj
    have := weight_le_one a b i
    omega

theorem lie_eq_smul_centralRoot {a b : ι} (hab : a ≠ b) (X Y : positive a b) :
    ⁅X, Y⁆ = (⁅(X : Mat), (Y : Mat)⁆ a b) • centralRoot hab := by
  apply Subtype.ext
  ext i j
  change ⁅(X : Mat), (Y : Mat)⁆ i j =
    (⁅(X : Mat), (Y : Mat)⁆ a b) * Matrix.single a b (1 : ℂ) i j
  by_cases hij : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := hij
    simp
  · have hne := not_and_or.mp hij
    have hne' : ¬ (a = i ∧ b = j) := fun h => hij ⟨h.1.symm, h.2.symm⟩
    rw [Ring.lie_def, Matrix.sub_apply, mul_eq_zero_of_ne_entry X.2 Y.2 hne,
      mul_eq_zero_of_ne_entry Y.2 X.2 hne]
    simp [hne']

theorem lie_centralRoot {a b : ι} (hab : a ≠ b) (X : positive a b) :
    ⁅centralRoot hab, X⁆ = 0 := by
  apply Subtype.ext
  ext i j
  change (Matrix.single a b (1 : ℂ) * (X : Mat)) i j -
    ((X : Mat) * Matrix.single a b (1 : ℂ)) i j = 0
  have hb : (X : Mat) b j = 0 := mem_positive.mp X.2 b j (by
    rw [weight_right hab]
    exact neg_one_le_weight a b j)
  have ha : (X : Mat) i a = 0 := mem_positive.mp X.2 i a (by
    rw [weight_left]
    exact weight_le_one a b i)
  have hleft : (Matrix.single a b (1 : ℂ) * (X : Mat)) i j = 0 := by
    by_cases hi : i = a
    · rw [hi, Matrix.single_mul_apply_same, hb, mul_zero]
    · exact Matrix.single_mul_apply_of_ne (1 : ℂ) a b i j hi X
  have hright : ((X : Mat) * Matrix.single a b (1 : ℂ)) i j = 0 := by
    by_cases hj : j = b
    · rw [hj, Matrix.mul_single_apply_same, ha, zero_mul]
    · exact Matrix.mul_single_apply_of_ne (1 : ℂ) a b i j hj X
  rw [hleft, hright, sub_zero]

end Langlands.Algebra.RankOneMatrix
