import Langlands.Cohomology.Weights.PowerDescent
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Extension

/-! # Arithmetic of Weil numbers -/

open Polynomial

namespace Langlands.Cohomology.Weights

/-- In an algebraic extension of `ℚ`, the rational conjugates of an element
under one complex embedding are its values under all complex embeddings. -/
theorem isWeilNumber_iff_algHom {E : Type*} [Field E] [Algebra ℚ E]
    [Algebra.IsAlgebraic ℚ E] (ι : E →ₐ[ℚ] ℂ) (z : E) (q : ℕ) (w : ℤ) :
    IsWeilNumber q w (ι z) ↔ ∀ τ : E →ₐ[ℚ] ℂ, HasComplexWeight q w (τ z) := by
  have hz : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
  have hmin := minpoly.algHom_eq ι ι.injective z
  constructor
  · intro h τ
    apply h.2
    rw [hmin, aeval_algHom_apply, minpoly.aeval, map_zero]
  · intro h
    refine ⟨(hz.map ι).isAlgebraic, fun y hy => ?_⟩
    rw [hmin] at hy
    have hsplit (x : E) : ((minpoly ℚ x).map (algebraMap ℚ ℂ)).Splits :=
      IsAlgClosed.splits _
    have hy' : y ∈ (minpoly ℚ z).rootSet ℂ :=
      (mem_rootSet_of_ne (minpoly.ne_zero hz)).2 hy
    rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly_of_splits ℂ hsplit z] at hy'
    obtain ⟨τ, rfl⟩ := hy'
    exact h τ

/-- The product of Weil numbers for the same positive cardinality
has weight the sum of their weights. -/
theorem IsWeilNumber.mul {q : ℕ} (hq : 0 < q) {u v : ℤ} {x y : ℂ}
    (hx : IsWeilNumber q u x) (hy : IsWeilNumber q v y) :
    IsWeilNumber q (u + v) (x * y) := by
  let E := algebraicClosure ℚ ℂ
  let ι : E →ₐ[ℚ] ℂ := E.val
  let x' : E := ⟨x, mem_algebraicClosure_iff.mpr hx.1⟩
  let y' : E := ⟨y, mem_algebraicClosure_iff.mpr hy.1⟩
  change IsWeilNumber q (u + v) (ι (x' * y'))
  apply (isWeilNumber_iff_algHom ι (x' * y') q (u + v)).2
  intro τ
  have hxτ := (isWeilNumber_iff_algHom ι x' q u).1 hx τ
  have hyτ := (isWeilNumber_iff_algHom ι y' q v).1 hy τ
  unfold HasComplexWeight at *
  rw [map_mul, norm_mul, hxτ, hyτ]
  unfold radius
  rw [Int.cast_add, add_div, Real.rpow_add (Nat.cast_pos.mpr hq)]

/-- Integer powers multiply the weight, with the ground cardinality fixed. -/
theorem IsWeilNumber.zpow {q : ℕ} {w : ℤ} {z : ℂ}
    (h : IsWeilNumber q w z) (n : ℤ) :
    IsWeilNumber q (w * n) (z ^ n) := by
  let E := algebraicClosure ℚ ℂ
  let ι : E →ₐ[ℚ] ℂ := E.val
  let x : E := ⟨z, mem_algebraicClosure_iff.mpr h.1⟩
  rw [← show ι x = z from rfl, ← map_zpow₀]
  apply (isWeilNumber_iff_algHom ι (x ^ n) q (w * n)).2
  intro τ
  have ht := (isWeilNumber_iff_algHom ι x q w).1 h τ
  unfold HasComplexWeight at *
  rw [map_zpow₀, norm_zpow, ht]
  unfold radius
  rw [Int.cast_mul, ← Real.rpow_mul_intCast (Nat.cast_nonneg q)]
  congr 1
  ring

/-- Raising a Weil number to a natural power preserves its weight when
the cardinality is raised to that same power. -/
theorem IsWeilNumber.pow {q : ℕ} {w : ℤ} {z : ℂ}
    (h : IsWeilNumber q w z) (n : ℕ) :
    IsWeilNumber (q ^ n) w (z ^ n) := by
  let E := algebraicClosure ℚ ℂ
  let ι : E →ₐ[ℚ] ℂ := E.val
  let x : E := ⟨z, mem_algebraicClosure_iff.mpr h.1⟩
  rw [← show ι x = z from rfl, ← map_pow]
  apply (isWeilNumber_iff_algHom ι (x ^ n) (q ^ n) w).2
  intro τ
  have ht := (isWeilNumber_iff_algHom ι x q w).1 h τ
  unfold HasComplexWeight at *
  rw [map_pow, norm_pow, ht, Langlands.Global.Harris.radius_pow]

/-- The subgroup of complex units whose rational conjugates all have absolute
value one. The Weil condition also imposes algebraicity over `ℚ`. -/
def weilWeightZeroUnits (q : ℕ) (hq : 0 < q) : Subgroup ℂˣ where
  carrier := {u | IsWeilNumber q 0 (u : ℂ)}
  one_mem' := by
    change IsWeilNumber q 0 (1 : ℂ)
    simpa only [map_one] using
      (isWeilNumber_iff_algHom (Algebra.ofId ℚ ℂ) (1 : ℚ) q 0).2
        (fun τ => by simp [HasComplexWeight, radius])
  mul_mem' {u v} hu hv := by
    change IsWeilNumber q 0 ((u : ℂ) * (v : ℂ))
    simpa only [zero_add] using IsWeilNumber.mul hq hu hv
  inv_mem' {u} hu := by
    change IsWeilNumber q 0 (↑(u⁻¹) : ℂ)
    simpa only [Units.val_inv_eq_inv_val, zero_mul, zpow_neg_one] using
      IsWeilNumber.zpow hu (-1)

@[simp]
theorem mem_weilWeightZeroUnits {q : ℕ} {hq : 0 < q} {u : ℂˣ} :
    u ∈ weilWeightZeroUnits q hq ↔ IsWeilNumber q 0 (u : ℂ) :=
  Iff.rfl

end Langlands.Cohomology.Weights
