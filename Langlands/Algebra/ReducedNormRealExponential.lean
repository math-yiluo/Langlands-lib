import Langlands.Algebra.ReducedNormCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # The reduced norm of an exponential over the real numbers -/

noncomputable section

set_option autoImplicit false

namespace Langlands.HarmonicAnalysis.UnitConjugation

open NormedSpace

/-- A multiplicative map between real Banach algebras intertwines the exponential
with its Fréchet derivative at one. -/
theorem map_exp_of_hasFDerivAt_real {A B : Type*}
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (f : A →* B) (D : A →L[ℝ] B) (hf : HasFDerivAt f D 1) (x : A) :
    f (exp x) = exp (D x) := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  let : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B
  let g (t : ℝ) := f (exp (t • x))
  have hgadd (s t : ℝ) : g (s + t) = g s * g t := by
    change f (exp ((s + t) • x)) = f (exp (s • x)) * f (exp (t • x))
    rw [add_smul, exp_add_of_commute (((Commute.refl x).smul_left s).smul_right t), map_mul]
  have hexp : HasDerivAt (fun t : ℝ => exp (t • x)) x 0 := by
    simpa only [zero_smul, exp_zero, one_mul] using hasDerivAt_exp_smul_const x (0 : ℝ)
  have hgzero : HasDerivAt g (D x) 0 :=
    hf.comp_hasDerivAt_of_eq 0 hexp (by simp)
  have hg (t : ℝ) : HasDerivAt g (g t * D x) t := by
    have hshift := hgzero.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
    have hderiv : HasDerivAt (fun s => g t * g (s - t)) (g t * D x) t := by
      simpa only [Function.comp_apply, id_eq, one_smul] using hshift.const_mul (g t)
    have heq : (fun s => g t * g (s - t)) = g := by
      funext s
      rw [← hgadd, add_comm t, sub_add_cancel]
    rw [heq] at hderiv
    exact hderiv
  let h (t : ℝ) := g t * exp (t • (-D x))
  have hh (t : ℝ) : HasDerivAt h 0 t := by
    convert (hg t).mul (hasDerivAt_exp_smul_const' (-D x) t) using 1
    rw [neg_mul, mul_neg, mul_assoc, add_neg_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun t => (hh t).differentiableAt)
    (fun t => (hh t).deriv) 1 0
  have hprod : f (exp x) * exp (-D x) = 1 := by simpa [h, g] using hconst
  calc
    f (exp x) = (f (exp x) * exp (-D x)) * exp (D x) := by
      rw [mul_assoc, ← exp_add_of_commute (Commute.refl (D x)).neg_left,
        neg_add_cancel, exp_zero, mul_one]
    _ = exp (D x) := by rw [hprod, one_mul]

end Langlands.HarmonicAnalysis.UnitConjugation

namespace Langlands.CentralSimple

open Langlands.HarmonicAnalysis.UnitConjugation Langlands.ReducedNorm
open scoped TensorProduct

universe u

variable (K A : Type u) [Field K] [Ring A] [Algebra K A]
  [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A]
  (R : Type*) [NormedCommRing R] [Algebra K R] [NormedAlgebra ℝ R] [CompleteSpace R]
  {C : Type*} [NormedRing C] [NormedAlgebra ℝ C] [CompleteSpace C] [Algebra R C]
  [IsScalarTower ℝ R C] [FiniteDimensional ℝ C]

/-- The reduced norm of a real Banach algebra exponential is the exponential of
the extended reduced trace. -/
theorem reducedNorm_exp_real (e : C ≃ₐ[R] R ⊗[K] A) (x : C) :
    reducedNorm K A R (e (NormedSpace.exp x)) =
      NormedSpace.exp (reducedTraceBaseChange K A R (e x)) :=
  map_exp_of_hasFDerivAt_real ((reducedNorm K A R).toMonoidHom.comp e.toMonoidHom)
    (reducedTraceContinuous K A ℝ R e) (hasFDerivAt_reducedNorm_one K A ℝ R e) x

end Langlands.CentralSimple
