import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ

/-! # Holomorphic Cayley–Hamilton identities -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Analysis

open Module Polynomial Set

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (T : X → Module.End ℂ F)

/-- The characteristic coefficients of a pointwise entire finite-dimensional
operator family are entire. -/
theorem differentiable_charpoly_coeff_of_apply
    (hT : ∀ v, Differentiable ℂ (fun z => T z v)) (j : ℕ) :
    Differentiable ℂ (fun z => (T z).charpoly.coeff j) := by
  let e := Module.finBasis ℂ F
  let ι := Fin (finrank ℂ F)
  let entries (z : X) (i : ι × ι) := LinearMap.toMatrix e e (T z) i.1 i.2
  have he (i : ι × ι) : Differentiable ℂ (fun z => entries z i) := by
    simp only [entries, LinearMap.toMatrix_apply]
    exact ((e.coord i.1).toContinuousLinearMap.differentiable).comp (hT (e i.2))
  have hpoly (p : MvPolynomial (ι × ι) ℂ) :
      Differentiable ℂ (fun z => MvPolynomial.eval (entries z) p) := by
    induction p using MvPolynomial.induction_on with
    | C c => simpa only [MvPolynomial.eval_C] using
        (differentiable_const (c := c) : Differentiable ℂ (fun _ : X => c))
    | add p q hp hq => simpa only [map_add, Pi.add_def] using hp.add hq
    | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X, Pi.mul_def] using hp.mul (he i)
  have hcoeff (z : X) : (T z).charpoly.coeff j =
      MvPolynomial.eval (entries z) ((Matrix.charpoly.univ ℂ ι).coeff j) := by
    rw [← LinearMap.charpoly_toMatrix (T z) e]
    exact (Matrix.charpoly.univ_coeff_eval₂Hom ι (RingHom.id ℂ) (entries z) j).symm
  simp_rw [hcoeff]
  exact hpoly _

private theorem charpoly_coeff_zero_ne_zero (B : Module.End ℂ F) (hB : IsUnit B) :
    B.charpoly.coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero, LinearMap.eval_charpoly, map_zero, zero_sub]
  exact (LinearMap.isUnit_det _ hB.neg).ne_zero

/-- The coefficient of the `(j+1)`st power in the Cayley–Hamilton expression
for the identity of an invertible endomorphism. -/
def cayleyHamiltonPositivePowerCoefficient (B : Module.End ℂ F) (j : ℕ) : ℂ :=
  -B.charpoly.coeff (j + 1) / B.charpoly.coeff 0

/-- The positive-power coefficients are holomorphic on the invertible locus
of a pointwise entire family. -/
theorem differentiableOn_cayleyHamiltonPositivePowerCoefficient
    (hT : ∀ v, Differentiable ℂ (fun z => T z v)) (j : ℕ) :
    DifferentiableOn ℂ (fun z => cayleyHamiltonPositivePowerCoefficient (T z) j)
      {z | IsUnit (T z)} := by
  simp only [cayleyHamiltonPositivePowerCoefficient, div_eq_mul_inv]
  apply (differentiable_charpoly_coeff_of_apply T hT (j + 1)).neg.differentiableOn.mul
  exact (differentiable_charpoly_coeff_of_apply T hT 0).differentiableOn.inv
    (fun z hz => charpoly_coeff_zero_ne_zero (T z) hz)

/-- The identity is a linear combination of the first positive powers of an
invertible finite-dimensional endomorphism. -/
theorem sum_cayleyHamiltonPositivePowerCoefficient (B : Module.End ℂ F) (hB : IsUnit B) :
    (∑ j ∈ Finset.range (finrank ℂ F), cayleyHamiltonPositivePowerCoefficient B j • B ^ (j + 1)) =
      1 := by
  let p := B.charpoly
  have hzero : (∑ j ∈ Finset.range (finrank ℂ F), p.coeff (j + 1) • B ^ (j + 1)) +
      p.coeff 0 • 1 = 0 := by
    simpa only [p, aeval_def, eval₂_eq_sum_range, LinearMap.charpoly_natDegree,
      Finset.sum_range_succ', pow_zero, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      using B.aeval_self_charpoly
  have hsum : (∑ j ∈ Finset.range (finrank ℂ F), p.coeff (j + 1) • B ^ (j + 1)) =
      -(p.coeff 0 • 1) := eq_neg_of_add_eq_zero_left hzero
  calc
    _ = -(p.coeff 0)⁻¹ • (∑ j ∈ Finset.range (finrank ℂ F), p.coeff (j + 1) • B ^ (j + 1)) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_smul]
      congr 1
      simp only [cayleyHamiltonPositivePowerCoefficient, p, div_eq_mul_inv, mul_neg, mul_comm]
    _ = 1 := by
      rw [hsum, smul_neg, smul_smul, neg_mul, inv_mul_cancel₀ (charpoly_coeff_zero_ne_zero _ hB),
        neg_smul, one_smul, neg_neg]

end Langlands.Analysis
