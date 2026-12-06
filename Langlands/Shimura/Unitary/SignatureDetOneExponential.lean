import Langlands.Shimura.Unitary.SignatureUnitaryCentralCover
import Langlands.Shimura.Unitary.SimilitudeArchimedean
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Exponentials in the determinant-one signature group
-/

noncomputable section

namespace Langlands.Shimura

open NormedSpace
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) ℂ

local instance signatureDetOneExponentialNormedAlgebraRat : NormedAlgebra ℚ M :=
  NormedAlgebra.restrictScalars ℚ ℂ M

private theorem differentiable_det : Differentiable ℂ (Matrix.det : M → ℂ) := by
  intro A
  change DifferentiableAt ℂ (fun B : M => B.det) A
  simp_rw [Matrix.det_apply']
  apply DifferentiableAt.fun_sum
  intro σ _
  apply DifferentiableAt.const_mul
  exact (HasFDerivAt.finsetProd (u := Finset.univ) fun i _ =>
    (Matrix.entryLinearMap ℂ ℂ (σ i) i).toContinuousLinearMap.hasFDerivAt (x := A)).differentiableAt

private theorem hasDerivAt_det_exp_smul_zero (A : M) :
    HasDerivAt (fun t : ℂ => (exp (t • A)).det) A.trace 0 := by
  let p := (1 + (Polynomial.X : Polynomial ℂ) • A.map Polynomial.C).det
  have heval (t : ℂ) : p.eval t = (1 + t • A).det := by
    change (Polynomial.evalRingHom t) (1 + Polynomial.X • A.map Polynomial.C).det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    change Polynomial.eval t ((1 : Matrix (Fin n) (Fin n) (Polynomial ℂ)) i j +
      Polynomial.X * Polynomial.C (A i j)) = (1 : M) i j + t * A i j
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    by_cases hij : i = j <;>
      simp only [Matrix.one_apply, hij, ite_true, ite_false, Polynomial.eval_one, Polynomial.eval_zero]
  have hp : HasDerivAt (fun t : ℂ => (1 + t • A).det) A.trace 0 := by
    simpa only [heval, show p.derivative.eval 0 = A.trace from
      Matrix.derivative_det_one_add_X_smul A] using p.hasDerivAt (0 : ℂ)
  have hline : HasDerivAt (fun t : ℂ => (1 : M) + t • A) A 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const A).const_add (1 : M)
  have hexp : HasDerivAt (fun t : ℂ => exp (t • A)) A 0 := by
    simpa only [zero_smul, exp_zero, one_mul] using hasDerivAt_exp_smul_const A (0 : ℂ)
  have hd := (differentiable_det (1 : M)).hasFDerivAt
  have hdp := hd.comp_hasDerivAt_of_eq (0 : ℂ) hline (by simp)
  have hde := hd.comp_hasDerivAt_of_eq (0 : ℂ) hexp (by simp)
  rw [hp.unique hdp]
  exact hde

/-- The exponential of a trace-zero complex matrix has determinant one. -/
theorem det_exp_eq_one_of_trace_eq_zero (A : M) (hA : A.trace = 0) :
    (exp A).det = 1 := by
  let f : ℂ → ℂ := fun t => (exp (t • A)).det
  have hadd (s t : ℂ) : f (s + t) = f s * f t := by
    simp only [f, add_smul, exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t),
      Matrix.det_mul]
  have hzero : HasDerivAt f 0 0 := hA ▸ hasDerivAt_det_exp_smul_zero A
  have h (t : ℂ) : HasDerivAt f 0 t := by
    have hs := (hasDerivAt_id t).sub_const t
    have ht := hzero.comp_of_eq t hs (sub_self t).symm
    have hmul : HasDerivAt (fun s => f (s - t) * f t) 0 t := by
      simpa only [Function.comp_apply, id_eq, zero_mul] using ht.mul_const (f t)
    have heq : (fun s => f (s - t) * f t) = f := by
      funext s
      rw [← hadd, sub_add_cancel]
    rw [heq] at hmul
    exact hmul
  simpa [f] using is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    (fun t => (h t).deriv) 1 0

variable (r : ℕ)

private theorem exp_unit_mem_signatureUnitary (A : M)
    (hA : signatureAdjoint n r A = -A) :
    (Matrix.isUnit_exp A).unit ∈ signatureUnitary n r := by
  apply ((signatureAdjoint n r).mem_unitary_iff _).mpr
  change (Matrix.isUnit_exp A).unit.val *
    signatureAdjoint n r (Matrix.isUnit_exp A).unit.val = 1
  rw [IsUnit.unit_spec, AlgebraInvolution.apply_exp, hA,
    ← exp_add_of_commute (Commute.refl A).neg_right, add_neg_cancel, exp_zero]

/-- Exponentiation of a trace-zero matrix skew-adjoint for the signature form. -/
def signatureDetOneExp (A : M) (hA : signatureAdjoint n r A = -A) (htrace : A.trace = 0) :
    signatureDetOne n r := by
  refine ⟨⟨(Matrix.isUnit_exp A).unit, exp_unit_mem_signatureUnitary r A hA⟩, ?_⟩
  apply Circle.ext
  change (Matrix.isUnit_exp A).unit.val.det = 1
  rw [IsUnit.unit_spec]
  exact det_exp_eq_one_of_trace_eq_zero A htrace

@[simp] theorem signatureDetOneExp_matrix (A : M) (hA : signatureAdjoint n r A = -A)
    (htrace : A.trace = 0) : (signatureDetOneExp r A hA htrace).val.val.val = exp A :=
  IsUnit.unit_spec _

end Langlands.Shimura
