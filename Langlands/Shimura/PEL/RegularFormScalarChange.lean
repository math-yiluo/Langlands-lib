import Langlands.Shimura.PEL.RegularSkewForms
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-! # Scalar extension of regular twists -/

noncomputable section

open scoped TensorProduct

namespace Langlands.Shimura.PEL

/-- The extension of a rational regular twist is right multiplication by
its diagonal image in the first variable of the extended form. -/
theorem regularFormTwist_baseChange {A : Type*} [Ring A] [Algebra ℚ A]
    (ψ : LinearMap.BilinForm ℚ A) (s : Aˣ) (R : Type*) [CommRing R] [Algebra ℚ R] :
    (regularFormTwist ψ s).baseChange R =
      (ψ.baseChange R).compLeft (LinearMap.mulRight R ((1 : R) ⊗ₜ[ℚ] (s : A))) := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  | tmul r a =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul t b =>
      change (regularFormTwist ψ s).baseChange R (r ⊗ₜ[ℚ] a) (t ⊗ₜ[ℚ] b) =
        ψ.baseChange R ((r ⊗ₜ[ℚ] a) * ((1 : R) ⊗ₜ[ℚ] (s : A))) (t ⊗ₜ[ℚ] b)
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        LinearMap.BilinForm.baseChange_tmul, regularFormTwist_apply]

theorem baseChange_neg_form {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ψ : LinearMap.BilinForm ℚ V) : (-ψ).baseChange ℝ = -(ψ.baseChange ℝ) := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  | tmul r a =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul t b => simp only [LinearMap.BilinForm.baseChange_tmul, LinearMap.neg_apply, neg_smul]

end Langlands.Shimura.PEL
