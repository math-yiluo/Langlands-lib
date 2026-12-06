import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel

/-! # The filtration of upper triangular matrices by distance from the diagonal -/

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzUnramified.Satake

/-- A family of square matrices over possibly varying coefficient types. -/
abbrev MatrixFamily {P : Type*} (F : P → Type*) (n : ℕ) :=
  ∀ w : P, Matrix (Fin n) (Fin n) (F w)

variable {P : Type*} {F : P → Type*} [∀ w, Ring (F w)] {n : ℕ}

/-- Every entry at distance less than `d` above the diagonal is zero, including
the entries below the diagonal. -/
def MatrixDepth (d : ℕ) (X : MatrixFamily F n) : Prop :=
  ∀ w i j, j.val < i.val + d → X w i j = 0

namespace MatrixDepth

variable {a b d : ℕ} {X Y : MatrixFamily F n}

theorem mono (h : MatrixDepth b X) (hab : a ≤ b) : MatrixDepth a X :=
  fun w i j hij => h w i j (by omega)

theorem zero : MatrixDepth (F := F) (n := n) d 0 := fun _ _ _ _ => rfl

theorem one : MatrixDepth (F := F) (n := n) 0 1 := by
  intro w i j hij
  have hne : i ≠ j := by rintro rfl; omega
  simp [hne]

theorem add (hX : MatrixDepth d X) (hY : MatrixDepth d Y) :
    MatrixDepth (F := F) (n := n) d (X + Y) := by
  intro w i j hij
  simp [hX w i j hij, hY w i j hij]

theorem neg (hX : MatrixDepth d X) : MatrixDepth (F := F) (n := n) d (-X) := by
  intro w i j hij
  simp [hX w i j hij]

theorem sub (hX : MatrixDepth d X) (hY : MatrixDepth d Y) :
    MatrixDepth (F := F) (n := n) d (X - Y) := by
  rw [sub_eq_add_neg]
  exact hX.add hY.neg

theorem sum {J : Type*} (s : Finset J) (f : J → MatrixFamily F n)
    (h : ∀ j ∈ s, MatrixDepth d (f j)) :
    MatrixDepth (F := F) (n := n) d (∑ j ∈ s, f j) := by
  intro w i j hij
  simp only [Finset.sum_apply, Matrix.sum_apply]
  exact Finset.sum_eq_zero fun k hk => h k hk w i j hij

theorem mul (hX : MatrixDepth a X) (hY : MatrixDepth b Y) :
    MatrixDepth (F := F) (n := n) (a + b) (X * Y) := by
  intro w i j hij
  simp only [Pi.mul_apply, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : k.val < i.val + a
  · rw [hX w i k hik, zero_mul]
  · rw [hY w k j (by omega), mul_zero]

theorem smul {R : Type*} [∀ w, SMulZeroClass R (F w)] (r : R) (hX : MatrixDepth d X) :
    MatrixDepth (F := F) (n := n) d (r • X) := by
  intro w i j hij
  simp [hX w i j hij]

theorem pow (hX : MatrixDepth d X) (k : ℕ) :
    MatrixDepth (F := F) (n := n) (k * d) (X ^ k) := by
  induction k with
  | zero => simpa only [pow_zero, Nat.zero_mul] using (one (F := F) (n := n))
  | succ k ih => simpa only [Nat.succ_mul, pow_succ] using ih.mul hX

theorem eq_zero (h : MatrixDepth n X) : X = 0 := by
  funext w i j
  exact h w i j (by omega)

/-- A difference of powers preserves the depth of a difference of upper triangular matrices. -/
theorem pow_sub_pow (hX : MatrixDepth 0 X) (hY : MatrixDepth 0 Y)
    (hXY : MatrixDepth (F := F) (n := n) d (X - Y)) (k : ℕ) :
    MatrixDepth (F := F) (n := n) d (X ^ k - Y ^ k) := by
  induction k with
  | zero => simpa only [pow_zero, sub_self] using (zero (F := F) (n := n) (d := d))
  | succ k ih =>
    have hpow : MatrixDepth (F := F) (n := n) 0 (Y ^ k) := by simpa using hY.pow k
    rw [show X ^ (k + 1) - Y ^ (k + 1) = (X ^ k - Y ^ k) * X + Y ^ k * (X - Y) by
      rw [pow_succ, pow_succ, sub_mul, mul_sub]; abel]
    exact ((ih.mul hX).mono (by omega)).add ((hpow.mul hXY).mono (by omega))

end MatrixDepth

variable {d : ℕ} {X Y : MatrixFamily F n}

/-- The finite geometric sum giving the inverse of `1 - X` for a strictly upper
triangular matrix family `X`. -/
def upperGeometricSum (X : MatrixFamily F n) : MatrixFamily F n :=
  ∑ k ∈ Finset.range (n + 1), X ^ k

theorem upperGeometricSum_mul_one_sub (hX : MatrixDepth 1 X) :
    upperGeometricSum X * (1 - X) = 1 := by
  rw [upperGeometricSum, geom_sum_mul_neg, (((hX.pow (n + 1)).mono
    (by omega : n ≤ (n + 1) * 1)).eq_zero), sub_zero]

theorem one_sub_mul_upperGeometricSum (hX : MatrixDepth 1 X) :
    (1 - X) * upperGeometricSum X = 1 := by
  rw [upperGeometricSum, mul_neg_geom_sum, (((hX.pow (n + 1)).mono
    (by omega : n ≤ (n + 1) * 1)).eq_zero), sub_zero]

theorem upperGeometricSum_sub_one_depth (hX : MatrixDepth 1 X) :
    MatrixDepth (F := F) (n := n) 1 (upperGeometricSum X - 1) := by
  rw [upperGeometricSum, Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
  exact MatrixDepth.sum _ _ fun k _ => (hX.pow (k + 1)).mono (by omega)

theorem upperGeometricSum_sub_depth (hX : MatrixDepth 0 X) (hY : MatrixDepth 0 Y)
    (hXY : MatrixDepth (F := F) (n := n) d (X - Y)) :
    MatrixDepth (F := F) (n := n) d (upperGeometricSum X - upperGeometricSum Y) := by
  rw [upperGeometricSum, upperGeometricSum, ← Finset.sum_sub_distrib]
  exact MatrixDepth.sum _ _ fun k _ => MatrixDepth.pow_sub_pow hX hY hXY k

end Langlands.Shimura.KottwitzUnramified.Satake
