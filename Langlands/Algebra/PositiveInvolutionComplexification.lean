import Langlands.Algebra.PositiveInvolution
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Complex

/-! # The conjugate extension of a positive involution -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.Shimura.AlgebraInvolution

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Extend a real algebra involution to the complexification by conjugating the
scalar and applying the involution to the real factor. -/
def conjBaseChange (σ : AlgebraInvolution ℝ A) : AlgebraInvolution ℝ (ℂ ⊗[ℝ] A) where
  linear := ((σ.baseChange ℂ).linear.restrictScalars ℝ).comp
    (changeCoefficients Complex.conjAe.toAlgHom).toLinearMap
  map_one := by
    change (σ.baseChange ℂ) (changeCoefficients Complex.conjAe.toAlgHom 1) = 1
    rw [_root_.map_one, apply_one]
  map_mul x y := by
    change (σ.baseChange ℂ) (changeCoefficients Complex.conjAe.toAlgHom (x * y)) =
      (σ.baseChange ℂ) (changeCoefficients Complex.conjAe.toAlgHom y) *
        (σ.baseChange ℂ) (changeCoefficients Complex.conjAe.toAlgHom x)
    rw [_root_.map_mul, apply_mul]
  involutive x := by
    change (σ.baseChange ℂ) (changeCoefficients Complex.conjAe.toAlgHom
      ((σ.baseChange ℂ) (changeCoefficients Complex.conjAe.toAlgHom x))) = x
    rw [changeCoefficients_involution, apply_apply]
    induction x using TensorProduct.inductionOn with
    | tmul z a =>
      simp
    | add x y hx hy => simp only [map_add, hx, hy]

@[simp] theorem conjBaseChange_tmul (σ : AlgebraInvolution ℝ A) (z : ℂ) (x : A) :
    σ.conjBaseChange (z ⊗ₜ[ℝ] x) = star z ⊗ₜ[ℝ] σ x := by
  change (σ.baseChange ℂ) (changeCoefficients Complex.conjAe.toAlgHom (z ⊗ₜ[ℝ] x)) = _
  simp

private theorem exists_tensor_parts (z : ℂ ⊗[ℝ] A) :
    ∃ x y : A, z = (1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y := by
  induction z using TensorProduct.inductionOn with
  | tmul z x =>
    refine ⟨z.re • x, z.im • x, ?_⟩
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    apply Complex.ext <;> simp
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a + c, b + d, by rw [TensorProduct.tmul_add, TensorProduct.tmul_add]; abel⟩

private def leftTrace (A : Type*) [Ring A] [Algebra ℝ A] : A →ₗ[ℝ] ℝ :=
  (LinearMap.trace ℝ A).comp (Algebra.lmul ℝ A).toLinearMap

variable [FiniteDimensional ℝ A]

private theorem leftTrace_tmul (z : ℂ) (x : A) :
    leftTrace (ℂ ⊗[ℝ] A) (z ⊗ₜ[ℝ] x) = 2 * z.re * leftTrace A x := by
  have hlmul : Algebra.lmul ℝ (ℂ ⊗[ℝ] A) (z ⊗ₜ[ℝ] x) =
      TensorProduct.map (Algebra.lmul ℝ ℂ z) (Algebra.lmul ℝ A x) := by
    apply TensorProduct.ext'
    intro w y
    exact Algebra.TensorProduct.tmul_mul_tmul z w x y
  change LinearMap.trace ℝ _ (Algebra.lmul ℝ _ _) = _
  rw [hlmul, LinearMap.trace_tensorProduct', ← Algebra.trace_apply, Algebra.trace_complex_apply]
  rfl

/-- The conjugate extension of a positive real involution is positive when the
complexification is regarded as a real algebra. -/
theorem IsPositive.conjBaseChange {σ : AlgebraInvolution ℝ A} (hσ : σ.IsPositive) :
    σ.conjBaseChange.IsPositive := by
  intro z hz
  obtain ⟨x, y, rfl⟩ := exists_tensor_parts z
  change 0 < leftTrace (ℂ ⊗[ℝ] A) _
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  simp only [conjBaseChange_tmul, star_one, hI, add_mul, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, neg_mul, Complex.I_mul_I, neg_neg,
    map_add, leftTrace_tmul, Complex.one_re, Complex.I_re, Complex.neg_re, neg_zero, mul_zero,
    zero_mul, zero_add, add_zero]
  have hnonneg (a : A) : 0 ≤ leftTrace A (σ a * a) := by
    by_cases ha : a = 0
    · simp [ha]
    · exact (hσ a ha).le
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by
      intro hy
      exact hz (by simp [hx, hy])
    have hypos : 0 < leftTrace A (σ y * y) := hσ y hy
    linarith [hypos, hnonneg x]
  · have hxpos : 0 < leftTrace A (σ x * x) := hσ x hx
    linarith [hxpos, hnonneg y]

end Langlands.Shimura.AlgebraInvolution
