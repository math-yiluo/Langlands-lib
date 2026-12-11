import Langlands.Algebra.LieHomExponentialConjugationStatement
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.NoncommRing

/-! # Proof of compatibility with exponential conjugation -/

set_option autoImplicit false

universe u v

namespace Langlands.Algebra

open NormedSpace

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Compatibility of a continuous Lie homomorphism with exponential conjugation. -/
theorem lieHomExponentialConjugation : LieHomExponentialConjugationStatement.{u, v} := by
  intro A _ _ _ B _ _ _ f hf X Y
  let F (t : ℂ) := exp (t • Y) * X * exp (t • (-Y))
  have hF (t : ℂ) : HasDerivAt F ⁅Y, F t⁆ t := by
    have hpos := hasDerivAt_exp_smul_const' Y t
    have hneg := hasDerivAt_exp_smul_const (-Y) t
    convert (hpos.mul_const X).mul hneg using 1
    simp only [F, Ring.lie_def]
    noncomm_ring
  let fL : A →L[ℂ] B := ⟨f.toLinearMap, hf⟩
  let G (t : ℂ) := exp (t • (-f Y)) * f (F t) * exp (t • f Y)
  have hG (t : ℂ) : HasDerivAt G 0 t := by
    have h := fL.hasFDerivAt.comp_hasDerivAt t (hF t)
    change HasDerivAt (fun s => f (F s)) (f ⁅Y, F t⁆) t at h
    rw [LieHom.map_lie, Ring.lie_def] at h
    have hneg := hasDerivAt_exp_smul_const (-f Y) t
    have hpos := hasDerivAt_exp_smul_const' (f Y) t
    convert (hneg.mul h).mul hpos using 1
    simp only [Pi.mul_apply]
    noncomm_ring
  have he := is_const_of_deriv_eq_zero (fun t => (hG t).differentiableAt)
    (fun t => (hG t).deriv) 1 0
  simp only [F, G, one_smul, zero_smul, exp_zero, one_mul, mul_one] at he
  let : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  have hinv : exp (f Y) * exp (-f Y) = 1 := by
    rw [← exp_add_of_commute (Commute.refl (f Y)).neg_right, add_neg_cancel, exp_zero]
  calc
    f (exp Y * X * exp (-Y)) =
        exp (f Y) * (exp (-f Y) * f (exp Y * X * exp (-Y)) * exp (f Y)) * exp (-f Y) := by
      symm
      calc
        _ = (exp (f Y) * exp (-f Y)) * f (exp Y * X * exp (-Y)) *
            (exp (f Y) * exp (-f Y)) := by noncomm_ring
        _ = _ := by simp only [hinv, one_mul, mul_one]
    _ = exp (f Y) * f X * exp (-f Y) := by rw [he]

end Langlands.Algebra
