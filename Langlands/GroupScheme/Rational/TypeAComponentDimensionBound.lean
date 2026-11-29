import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The dimension bound for a reductive group with only type A factors -/

universe u

namespace Langlands.GroupScheme

/-- Suppose the sum of the ranks of the derived factors is less than `r`, and this
sum plus the central torus dimension is at most `r`. The dimension calculated from
type A factors is at most `r²`. -/
def TypeAComponentDimensionBoundStatement : Prop :=
  ∀ (ι : Type u) [Fintype ι] (rank : ι → ℕ) (center r : ℕ),
    center + (∑ i, rank i) ≤ r → (∑ i, rank i) < r →
      center + (∑ i, (rank i ^ 2 + 2 * rank i)) ≤ r ^ 2

theorem typeAComponentDimensionBound : TypeAComponentDimensionBoundStatement.{u} := by
  classical
  intro ι _ rank center r htotal hderived
  let t := ∑ i, rank i
  have htotal' : center + t ≤ r := htotal
  have hderived' : t + 1 ≤ r := hderived
  have hrank (i : ι) : rank i ≤ t :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (rank j)) (Finset.mem_univ i)
  have hsq : (∑ i, rank i ^ 2) ≤ t ^ 2 := by
    calc
      (∑ i, rank i ^ 2) ≤ ∑ i, t * rank i :=
        Finset.sum_le_sum fun i _ => by
          rw [pow_two]
          exact Nat.mul_le_mul_right (rank i) (hrank i)
      _ = t ^ 2 := by rw [← Finset.mul_sum, pow_two]
  calc
    center + (∑ i, (rank i ^ 2 + 2 * rank i)) =
        center + (∑ i, rank i ^ 2) + 2 * t := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Nat.add_assoc]
    _ ≤ center + t ^ 2 + 2 * t := by omega
    _ ≤ r + t * (t + 1) := by
      rw [Nat.mul_add, Nat.mul_one, ← pow_two]
      omega
    _ ≤ r + t * r := Nat.add_le_add_left (Nat.mul_le_mul_left t hderived') r
    _ = r * (t + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm r t, Nat.add_comm]
    _ ≤ r ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_left r hderived'

end Langlands.GroupScheme
