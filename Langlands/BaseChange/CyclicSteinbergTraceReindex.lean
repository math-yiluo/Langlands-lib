import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Ring.Defs

/-!
# Diagonal reindexing in Waldspurger V.6

The terms contributing to the coefficient at `w * u` in Proposition V.6
are indexed by pairs `(y, z)` such that `y * (z * (w * u) * a) = w * u`.
Conjugation of `a` by `u` into the Levi Weyl subgroup makes the unique `y`
for each `z` range bijectively over that subgroup.
-/

open scoped BigOperators

universe uW uA uR

namespace Langlands.BaseChange

namespace CyclicSteinbergTraceReindex

variable {W : Type uW} [Group W] [Fintype W] [DecidableEq W]
variable (L : Subgroup W) [Fintype L]
variable {A : Type uA} [MulAction W A] {R : Type uR} [Semiring R]

/-- The specialized coefficient at `w * u` from the diagonal pairs in V.6. -/
def diagonalCoefficient (w : L) (u a : W) (ev : A → R) (x : A) (c : W → A) : R :=
  ∑ z : L, ∑ y : W,
    if y * ((z : W) * ((w : W) * u) * a) = (w : W) * u then
      ev (((w : W) * u * a)⁻¹ • x) * ev (((z : W) * ((w : W) * u) * a)⁻¹ • c y)
    else 0

/-- Reindex the specialized diagonal coefficient by the Levi Weyl subgroup. -/
theorem diagonalCoefficient_eq_sum_subgroup (w : L) (u a : W)
    (ev : A → R) (x : A) (c : W → A) (ha : u * a * u⁻¹ ∈ L)
    (hx : ev (((w : W) * u * a)⁻¹ • x) = ev (((w : W) * u)⁻¹ • x)) :
    diagonalCoefficient L w u a ev x c =
      ∑ y : L, ev (((w : W) * u)⁻¹ • x) * ev ((((w : W) * u)⁻¹ * (y : W)) • c y) := by
  let t : W := (w : W) * u
  have haInv : u * a⁻¹ * u⁻¹ ∈ L := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using L.inv_mem ha
  let b : L := ⟨t * a⁻¹ * t⁻¹, by
    simpa only [t, mul_inv_rev, mul_assoc] using
      L.mul_mem (L.mul_mem w.property haInv) (L.inv_mem w.property)⟩
  let e : L ≃ L := (Equiv.inv L).trans (Equiv.mulLeft b)
  have he (z : L) : (e z : W) = t * ((z : W) * t * a)⁻¹ := by
    change (t * a⁻¹ * t⁻¹) * (z : W)⁻¹ = t * ((z : W) * t * a)⁻¹
    simp only [mul_inv_rev, mul_assoc]
  let f : L → R := fun y => ev (t⁻¹ • x) * ev ((t⁻¹ * (y : W)) • c y)
  unfold diagonalCoefficient
  calc
    _ = ∑ z : L, f (e z) := by
      apply Finset.sum_congr rfl
      intro z _
      change (∑ y : W, if y * ((z : W) * t * a) = t then
        ev ((t * a)⁻¹ • x) * ev (((z : W) * t * a)⁻¹ • c y) else 0) = f (e z)
      have hdiag (y : W) : y * ((z : W) * t * a) = t ↔ y = (e z : W) := by
        rw [he, eq_mul_inv_iff_mul_eq]
      have hinv : ((z : W) * t * a)⁻¹ = t⁻¹ * (e z : W) := by
        rw [he, inv_mul_cancel_left]
      rw [Finset.sum_eq_single (e z : W)
        (fun y _ hne => ite_eq_right (fun hy => hne ((hdiag y).mp hy))) (by simp)]
      have hy := (hdiag (e z : W)).mpr rfl
      rw [ite_eq_left hy, hx, hinv]
    _ = ∑ y : L, f y := e.sum_comp f

end CyclicSteinbergTraceReindex

open CyclicSteinbergTraceReindex

/-- The specialized diagonal sum in Waldspurger V.6 is independent of `a`
when the first coefficient has the same value after specialization. -/
def CyclicSteinbergTraceReindexStatement : Prop :=
  ∀ (W : Type uW) [Group W] [Fintype W] [DecidableEq W]
    (L : Subgroup W) [Fintype L] (A : Type uA) [MulAction W A]
    (R : Type uR) [Semiring R] (w : L) (u a : W)
    (ev : A → R) (x : A) (c : W → A),
    u * a * u⁻¹ ∈ L →
    ev (((w : W) * u * a)⁻¹ • x) = ev (((w : W) * u)⁻¹ • x) →
    diagonalCoefficient L w u a ev x c =
      ∑ y : L, ev (((w : W) * u)⁻¹ • x) * ev ((((w : W) * u)⁻¹ * (y : W)) • c y)

theorem cyclicSteinbergTraceReindex : CyclicSteinbergTraceReindexStatement := by
  intro W _ _ _ L _ A _ R _ w u a ev x c ha hx
  exact diagonalCoefficient_eq_sum_subgroup L w u a ev x c ha hx

end Langlands.BaseChange
