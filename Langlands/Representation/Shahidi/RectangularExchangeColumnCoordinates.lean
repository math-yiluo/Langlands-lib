import Langlands.Representation.Shahidi.RectangularExchangeHaar
import Langlands.Representation.Shahidi.LeviJacquetIntegral

/-! # The column projection and the square inclusion -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear Matrix

universe u

variable {R : Type u} [CommRing R] {r c t : ℕ}

/-- The first block of columns of a two-block rectangle. -/
def exchangeColumnHead : Matrix (Fin r) (Fin (c + t)) R →+ Matrix (Fin r) (Fin c) R where
  toFun A := Matrix.of fun i j => A i (j.castAdd t)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The final block of columns of a two-block rectangle. -/
def exchangeColumnTail : Matrix (Fin r) (Fin (c + t)) R →+ Matrix (Fin r) (Fin t) R where
  toFun A := Matrix.of fun i j => A i (j.natAdd c)
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem exchangeColumnHead_apply (A : Matrix (Fin r) (Fin (c + t)) R) (i : Fin r) (j : Fin c) :
    exchangeColumnHead A i j = A i (j.castAdd t) := rfl

@[simp] theorem exchangeColumnTail_apply (A : Matrix (Fin r) (Fin (c + t)) R) (i : Fin r) (j : Fin t) :
    exchangeColumnTail A i j = A i (j.natAdd c) := rfl

@[simp] theorem exchangeColumnHead_join (X : Matrix (Fin r) (Fin c) R) (B : Matrix (Fin r) (Fin t) R) :
    exchangeColumnHead (exchangeJoinColumns X B) = X := by
  ext i j
  exact exchangeJoinColumns_left X B i j

@[simp] theorem exchangeColumnTail_join (X : Matrix (Fin r) (Fin c) R) (B : Matrix (Fin r) (Fin t) R) :
    exchangeColumnTail (exchangeJoinColumns X B) = B := by
  ext i j
  exact exchangeJoinColumns_right X B i j

@[simp] theorem exchangeJoinColumns_head_tail (A : Matrix (Fin r) (Fin (c + t)) R) :
    exchangeJoinColumns (exchangeColumnHead A : Matrix (Fin r) (Fin c) R)
      (exchangeColumnTail A : Matrix (Fin r) (Fin t) R) = A := by
  ext i j
  induction j using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]

/-- The square-coordinate inclusion, with the column block set to zero. -/
def exchangeColumnIncludeTail : Matrix (Fin r) (Fin t) R →+ Matrix (Fin r) (Fin (c + t)) R where
  toFun B := exchangeJoinColumns (0 : Matrix (Fin r) (Fin c) R) B
  map_zero' := by
    ext i j
    induction j using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]
  map_add' B D := by
    ext i j
    induction j using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]

@[simp] theorem exchangeColumnHead_includeTail (B : Matrix (Fin r) (Fin t) R) :
    exchangeColumnHead (exchangeColumnIncludeTail B) = (0 : Matrix (Fin r) (Fin c) R) :=
  exchangeColumnHead_join _ B

@[simp] theorem exchangeColumnTail_includeTail (B : Matrix (Fin r) (Fin t) R) :
    exchangeColumnTail (exchangeColumnIncludeTail (c := c) B) = B :=
  exchangeColumnTail_join _ B

@[simp] theorem exchangeColumnIncludeTail_tail_of_head_eq_zero
    (A : Matrix (Fin r) (Fin (c + t)) R) (h : exchangeColumnHead A = (0 : Matrix (Fin r) (Fin c) R)) :
    exchangeColumnIncludeTail (exchangeColumnTail A : Matrix (Fin r) (Fin t) R) = A := by
  change exchangeJoinColumns (0 : Matrix (Fin r) (Fin c) R) (exchangeColumnTail A) = A
  rw [← h, exchangeJoinColumns_head_tail]

@[simp] theorem exchangeColumnHead_smul (a : R) (A : Matrix (Fin r) (Fin (c + t)) R) :
    exchangeColumnHead (a • A) = a • (exchangeColumnHead A : Matrix (Fin r) (Fin c) R) := rfl

@[simp] theorem exchangeColumnTail_smul (a : R) (A : Matrix (Fin r) (Fin (c + t)) R) :
    exchangeColumnTail (a • A) = a • (exchangeColumnTail A : Matrix (Fin r) (Fin t) R) := rfl

@[simp] theorem exchangeColumnIncludeTail_smul (a : R) (B : Matrix (Fin r) (Fin t) R) :
    exchangeColumnIncludeTail (a • B) = (a • exchangeColumnIncludeTail B : Matrix (Fin r) (Fin (c + t)) R) := by
  ext i j
  change exchangeJoinColumns (0 : Matrix (Fin r) (Fin c) R) (a • B) i j =
    (a • exchangeJoinColumns (0 : Matrix (Fin r) (Fin c) R) B) i j
  induction j using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]

theorem exchangeColumnHead_mulLeft {k : ℕ} (a : Matrix (Fin k) (Fin r) R)
    (A : Matrix (Fin r) (Fin (c + t)) R) :
    exchangeColumnHead (a * A) = a * (exchangeColumnHead A : Matrix (Fin r) (Fin c) R) := by
  ext i j
  simp only [exchangeColumnHead_apply, Matrix.mul_apply]

/-- In the adjacent case, right multiplication by an upper unipotent
preserves the first column. -/
theorem exchangeColumnHead_mul_upperUnipotent (A : Matrix (Fin r) (Fin (1 + t)) R)
    (u : upperUnipotent (1 + t) R) :
    exchangeColumnHead (A * u.val.val) = (exchangeColumnHead A : Matrix (Fin r) (Fin 1) R) := by
  ext i j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  simp only [exchangeColumnHead_apply, Matrix.mul_apply]
  change ∑ k : Fin (1 + t), A i k * u.val k 0 = A i 0
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [UpperUnipotent.entry_eq_zero u (Fin.pos_iff_ne_zero.mpr hj), mul_zero]
  · simp

section Topology

variable [TopologicalSpace R]

theorem continuous_exchangeColumnHead :
    Continuous (exchangeColumnHead : Matrix (Fin r) (Fin (c + t)) R → Matrix (Fin r) (Fin c) R) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_apply (j.castAdd t)).comp (continuous_apply i)

theorem continuous_exchangeColumnTail :
    Continuous (exchangeColumnTail : Matrix (Fin r) (Fin (c + t)) R → Matrix (Fin r) (Fin t) R) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_apply (j.natAdd c)).comp (continuous_apply i)

omit [CommRing R] in
theorem continuous_joinExchangeColumns :
    Continuous (fun z : Matrix (Fin r) (Fin c) R × Matrix (Fin r) (Fin t) R => exchangeJoinColumns z.1 z.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  induction j using Fin.addCases with
  | left j =>
    simp only [exchangeJoinColumns_left]
    exact (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  | right j =>
    simp only [exchangeJoinColumns_right]
    exact (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)

/-- Joining successive column blocks is a homeomorphism. -/
def exchangeJoinColumnsHomeomorph :
    Matrix (Fin r) (Fin c) R × Matrix (Fin r) (Fin t) R ≃ₜ Matrix (Fin r) (Fin (c + t)) R where
  toFun z := exchangeJoinColumns z.1 z.2
  invFun A := (exchangeColumnHead A, exchangeColumnTail A)
  left_inv z := Prod.ext (exchangeColumnHead_join z.1 z.2) (exchangeColumnTail_join z.1 z.2)
  right_inv := exchangeJoinColumns_head_tail
  continuous_toFun := continuous_joinExchangeColumns
  continuous_invFun := (continuous_exchangeColumnHead (c := c) (t := t)).prodMk continuous_exchangeColumnTail

/-- The first block projection is open as well as continuous. -/
theorem isOpenMap_exchangeColumnHead :
    IsOpenMap (exchangeColumnHead : Matrix (Fin r) (Fin (c + t)) R → Matrix (Fin r) (Fin c) R) :=
  isOpenMap_fst.comp (exchangeJoinColumnsHomeomorph (r := r) (c := c) (t := t) (R := R)).symm.isOpenMap

theorem continuous_exchangeColumnIncludeTail :
    Continuous (exchangeColumnIncludeTail : Matrix (Fin r) (Fin t) R → Matrix (Fin r) (Fin (c + t)) R) :=
  continuous_joinExchangeColumns.comp (continuous_const.prodMk continuous_id)

end Topology

end Langlands.Shahidi
