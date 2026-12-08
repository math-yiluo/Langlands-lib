import Langlands.Algebra.AdjointCharacteristicCoefficients
import Langlands.Algebra.ReductiveCenterProjection
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Basic.Real.Basic

/-! # An invariant polynomial positive on split abelian fixed spaces -/

noncomputable section

namespace Langlands.Algebra

open LieAlgebra Module
open scoped Nat

variable {L ι κ : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [HasCentralRadical ℝ L] [Fintype ι] [DecidableEq ι] [Fintype κ]

local notation "Z" => (center ℝ L : Submodule ℝ L)
local notation "n" => finrank ℝ L
local notation "P" => centerDerivedProjection (k := ℝ) (L := L)

/-- The sum of squares of powers of the nonleading adjoint characteristic
coefficients and the central coordinates, all in degree `2 * n!`. -/
def adjointFixedSpacePolynomial (b : Basis ι ℝ L) (c : Basis κ ℝ Z) : MvPolynomial ι ℝ :=
  (∑ i : Fin n, (adjointCharacteristicCoefficient b i ^ (n ! / (n - i))) ^ 2) +
    ∑ j : κ, (((P).toMvPolynomial b c j) ^ (n !)) ^ 2

/-- The common degree is twice the factorial of the Lie algebra dimension. -/
theorem adjointFixedSpacePolynomial_isHomogeneous (b : Basis ι ℝ L) (c : Basis κ ℝ Z) :
    (adjointFixedSpacePolynomial b c).IsHomogeneous (n ! * 2) := by
  apply MvPolynomial.IsHomogeneous.add
  · apply MvPolynomial.IsHomogeneous.sum
    intro i _
    have hd : n - (i : ℕ) ∣ n ! :=
      Nat.dvd_factorial (Nat.sub_pos_of_lt i.isLt) (Nat.sub_le _ _)
    have h := (adjointCharacteristicCoefficient_isHomogeneous b
      (Nat.add_sub_of_le i.isLt.le)).pow (n ! / (n - i))
    rw [mul_comm, Nat.div_mul_cancel hd] at h
    exact h.pow 2
  · apply MvPolynomial.IsHomogeneous.sum
    intro j _
    simpa only [one_mul] using (((P).toMvPolynomial_isHomogeneous b c j).pow (n !)).pow 2

private theorem eval_center_coordinate (b : Basis ι ℝ L) (c : Basis κ ℝ Z) (j : κ) (x : L) :
    MvPolynomial.eval (b.repr x) ((P).toMvPolynomial b c j) = c.repr ((P) x) j := by
  rw [LinearMap.toMvPolynomial_eval_eq_apply, LinearEquiv.symm_apply_apply]

/-- A Lie algebra automorphism fixing the center pointwise preserves the
polynomial function. -/
theorem eval_adjointFixedSpacePolynomial_apply_equiv (b : Basis ι ℝ L) (c : Basis κ ℝ Z)
    (e : L ≃ₗ⁅ℝ⁆ L) (he : ∀ z ∈ Z, e z = z) (x : L) :
    MvPolynomial.eval (b.repr (e x)) (adjointFixedSpacePolynomial b c) =
      MvPolynomial.eval (b.repr x) (adjointFixedSpacePolynomial b c) := by
  simp only [adjointFixedSpacePolynomial, map_add, map_sum, map_pow, eval_center_coordinate,
    eval_adjointCharacteristicCoefficient_apply_equiv, centerDerivedProjection_apply_equiv e he]

/-- The polynomial is positive on the nonzero part of a complementary abelian
fixed space. -/
theorem eval_adjointFixedSpacePolynomial_pos (b : Basis ι ℝ L) (c : Basis κ ℝ Z)
    (e : L ≃ₗ⁅ℝ⁆ L)
    (hsplit : IsCompl (LinearMap.range (e.toLinearMap - LinearMap.id))
      (LinearMap.ker (e.toLinearMap - LinearMap.id)))
    (habelian : ∀ x y : L, e x = x → e y = y → ⁅x, y⁆ = 0)
    {x : L} (hx : e x = x) (hx0 : x ≠ 0) :
    0 < MvPolynomial.eval (b.repr x) (adjointFixedSpacePolynomial b c) := by
  let a (i : Fin n) : ℝ :=
    MvPolynomial.eval (b.repr x) (adjointCharacteristicCoefficient b i) ^ (n ! / (n - i))
  let z (j : κ) : ℝ := c.repr ((P) x) j ^ (n !)
  have heval : MvPolynomial.eval (b.repr x) (adjointFixedSpacePolynomial b c) =
      (∑ i, a i ^ 2) + ∑ j, z j ^ 2 := by
    simp only [adjointFixedSpacePolynomial, map_add, map_sum, map_pow, eval_center_coordinate, a, z]
  rw [heval]
  by_contra! h
  have ha : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hz : 0 ≤ ∑ j, z j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have ha0 : ∑ i, a i ^ 2 = 0 := le_antisymm (le_trans (le_add_of_nonneg_right hz) h) ha
  have hz0 : ∑ j, z j ^ 2 = 0 := le_antisymm (le_trans (le_add_of_nonneg_left ha) h) hz
  have hnil : IsNilpotent (ad ℝ L x) := by
    apply (forall_eval_adjointCharacteristicCoefficient_eq_zero_iff b x).mp
    intro i hi
    have havi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp ha0
      ⟨i, hi⟩ (Finset.mem_univ _)
    exact eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero havi)
  have hPx : (P) x = 0 := by
    apply c.repr.injective
    ext j
    have hzj := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hz0 j
      (Finset.mem_univ _)
    simpa only [map_zero, Finsupp.zero_apply] using
      (eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero hzj) : c.repr ((P) x) j = 0)
  have hcenter := mem_center_of_isNilpotent_ad_of_split_abelian_fixedSpace e hsplit habelian hx hnil
  have hproj := centerDerivedProjection_apply_center (k := ℝ) ⟨x, hcenter⟩
  rw [hPx] at hproj
  exact hx0 (congrArg Subtype.val hproj.symm)

end Langlands.Algebra
