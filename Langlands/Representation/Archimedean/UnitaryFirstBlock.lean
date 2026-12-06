import Langlands.Representation.Archimedean.ComplexSphericalLieGroup

/-! # The row stabilizer in a unitary group -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean.UnitaryFirstBlock

open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

local notation "Mat" n => Matrix (Fin n) (Fin n) ℂ
local notation "U" n => Matrix.unitaryGroup (Fin n) ℂ

private def optionBlock (A : Mat n) (z : ℂ) : Matrix (Option (Fin n)) (Option (Fin n)) ℂ
  | none, none => z
  | some i, some j => A i j
  | _, _ => 0

/-- The first coordinate has scalar block `z`, and the remaining coordinates
have block `A`. -/
def firstBlock (A : Mat n) (z : ℂ) : Mat (n + 1) :=
  Matrix.reindex (finSuccEquiv n).symm (finSuccEquiv n).symm (optionBlock A z)

@[simp] theorem firstBlock_zero_zero (A : Mat n) (z : ℂ) :
    firstBlock A z 0 0 = z := by
  simp [firstBlock, Matrix.reindex_apply, optionBlock]

@[simp] theorem firstBlock_zero_succ (A : Mat n) (z : ℂ) (j : Fin n) :
    firstBlock A z 0 j.succ = 0 := by
  simp [firstBlock, Matrix.reindex_apply, optionBlock]

@[simp] theorem firstBlock_succ_zero (A : Mat n) (z : ℂ) (i : Fin n) :
    firstBlock A z i.succ 0 = 0 := by
  simp [firstBlock, Matrix.reindex_apply, optionBlock]

@[simp] theorem firstBlock_succ_succ (A : Mat n) (z : ℂ) (i j : Fin n) :
    firstBlock A z i.succ j.succ = A i j := by
  simp [firstBlock, Matrix.reindex_apply, optionBlock]

theorem firstBlock_mul (A B : Mat n) (z w : ℂ) :
    firstBlock A z * firstBlock B w = firstBlock (A * B) (z * w) := by
  let e := Matrix.reindexAlgEquiv ℂ ℂ (finSuccEquiv n).symm
  change e (optionBlock A z) * e (optionBlock B w) = e (optionBlock (A * B) (z * w))
  rw [← map_mul]
  apply congrArg e
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;> simp [Matrix.mul_apply, Fintype.sum_option, optionBlock]

@[simp] theorem firstBlock_one : firstBlock (1 : Mat n) 1 = 1 := by
  apply Matrix.ext
  intro i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [Matrix.one_apply, eq_comm]

theorem firstBlock_star (A : Mat n) (z : ℂ) :
    star (firstBlock A z) = firstBlock (star A) (star z) := by
  apply Matrix.ext
  intro i j
  induction i using Fin.cases <;> induction j using Fin.cases <;> simp [Matrix.star_apply]

/-- Include the smaller unitary group with first coordinate fixed. -/
def firstUnitary : (U n) →* (U (n + 1)) where
  toFun k := ⟨firstBlock k 1, by
    rw [Matrix.mem_unitaryGroup_iff, firstBlock_star, star_one, firstBlock_mul, mul_one,
      Matrix.mem_unitaryGroup_iff.mp k.2, firstBlock_one]⟩
  map_one' := Subtype.ext firstBlock_one
  map_mul' k l := Subtype.ext (by
    change firstBlock ((k : Mat n) * (l : Mat n)) 1 =
      firstBlock (k : Mat n) 1 * firstBlock (l : Mat n) 1
    rw [firstBlock_mul, one_mul])

theorem firstUnitary_val (k : U n) : (firstUnitary k : Mat (n + 1)) = firstBlock k 1 := rfl

theorem continuous_firstUnitary : Continuous (firstUnitary (n := n)) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp only [firstBlock_zero_zero, firstBlock_zero_succ, firstBlock_succ_zero,
      firstBlock_succ_succ]
  all_goals first | exact continuous_const | exact continuous_subtype_val.matrix_elem _ _

theorem firstUnitary_injective : Function.Injective (firstUnitary (n := n)) := by
  intro k l h
  apply Subtype.ext
  ext i j
  exact congrArg (fun u : U (n + 1) => (u : Mat (n + 1)) i.succ j.succ) h

theorem exists_firstUnitary_of_row (u : U (n + 1))
    (hrow : ∀ j, (u : Mat (n + 1)) 0 j = Pi.single (M := fun _ => ℂ) 0 1 j) :
    ∃ k : U n, firstUnitary k = u := by
  let A : Mat (n + 1) := u
  have hr0 : A 0 0 = 1 := by simpa [A] using hrow 0
  have hrs (j : Fin n) : A 0 j.succ = 0 := by
    simpa [A, Pi.single_apply] using hrow j.succ
  have hcs (i : Fin n) : A i.succ 0 = 0 := by
    have h := congrArg (fun B : Mat (n + 1) => B i.succ 0) (Unitary.mul_star_self_of_mem u.2)
    change (A * star A) i.succ 0 = (1 : Mat (n + 1)) i.succ 0 at h
    simpa [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_succ, hr0, hrs, Matrix.one_apply] using h
  let B : Mat n := A.submatrix Fin.succ Fin.succ
  have hB : firstBlock B 1 = A := by
    ext i j
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp [hr0, hrs, hcs, B]
  have hu : A * star A = 1 := Matrix.mem_unitaryGroup_iff.mp u.2
  rw [← hB, firstBlock_star, firstBlock_mul, star_one, mul_one] at hu
  have hBu : B ∈ U n := Matrix.mem_unitaryGroup_iff.mpr (by
    ext i j
    simpa [Matrix.one_apply] using congrArg (fun C : Mat (n + 1) => C i.succ j.succ) hu)
  exact ⟨⟨B, hBu⟩, Subtype.ext hB⟩

/-- The differential of `firstUnitary`, with zero on the fixed line. -/
def firstBlockLie : (Mat n) →ₗ⁅ℂ⁆ (Mat (n + 1)) where
  toFun A := firstBlock A 0
  map_add' A B := by
    ext i j
    induction i using Fin.cases <;> induction j using Fin.cases <;> simp
  map_smul' c A := by
    ext i j
    induction i using Fin.cases <;> induction j using Fin.cases <;> simp
  map_lie' {A B} := by
    change firstBlock (A * B - B * A) 0 =
      firstBlock A 0 * firstBlock B 0 - firstBlock B 0 * firstBlock A 0
    rw [firstBlock_mul, firstBlock_mul, zero_mul]
    ext i j
    induction i using Fin.cases <;> induction j using Fin.cases <;> simp

theorem firstBlockLie_apply (A : Mat n) : firstBlockLie A = firstBlock A 0 := rfl

theorem hasDerivAt_firstUnitary (γ : ℝ → U n) (X : Mat n)
    (hX : ∀ i j, HasDerivAt (fun t => (γ t : Mat n) i j) (X i j) 0) (i j : Fin (n + 1)) :
    HasDerivAt (fun t => (firstUnitary (γ t) : Mat (n + 1)) i j) (firstBlockLie X i j) 0 := by
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp only [firstUnitary_val, firstBlockLie_apply, firstBlock_zero_zero, firstBlock_zero_succ,
      firstBlock_succ_zero, firstBlock_succ_succ]
  all_goals first | exact hasDerivAt_const _ _ | exact hX _ _

end Langlands.Archimedean.UnitaryFirstBlock
