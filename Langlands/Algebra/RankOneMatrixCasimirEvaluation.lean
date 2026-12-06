import Langlands.Algebra.RankOneMatrixCasimirProjection
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.LinearAlgebra.BilinearMap

/-! # Evaluation of the rank-one Casimir on left-covariant vectors -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Algebra.RankOneMatrix

open UniversalEnvelopingAlgebra Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {a b : Fin n}
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ Mat
local notation "j" => (ι ℂ)

/-- The evaluation scalar of the Casimir when the split and Levi terms have scalars
`x` and `levi`, respectively. -/
def traceSquareEvaluationScalar (n : ℕ) (x levi : ℂ) : ℂ :=
  (1 / 2) * x ^ 2 - ((n - 1 : ℕ) : ℂ) * x + levi

/-- Evaluation kills the mixed terms and sends the split square to the square of its
scalar. The Levi term is evaluated with its own scalar. -/
theorem traceSquare_eval_of_covariance (hab : a ≠ b) (R : U →ₐ[ℂ] Module.End ℂ V)
    (ev : V →ₗ[ℂ] W) (x levi : ℂ)
    (hpositive : ∀ X : positive a b, ev.comp (R (j (X : Mat))) = 0)
    (hsplit : ev.comp (R (j (splitElement a b))) = x • ev)
    (hlevi : ev.comp (R (leviTraceSquare a b)) = levi • ev) :
    ev.comp (R (traceSquare n)) = traceSquareEvaluationScalar n x levi • ev := by
  let e : U →ₗ[ℂ] (V →ₗ[ℂ] W) := (LinearMap.llcomp ℂ V V W ev).comp R.toLinearMap
  change e (traceSquare n) = _
  change e (j (splitElement a b)) = _ at hsplit
  change e (leviTraceSquare a b) = _ at hlevi
  have hmul (u v : U) : e (u * v) = (e u).comp (R v) := by
    change ev.comp (R (u * v)) = (ev.comp (R u)).comp (R v)
    rw [map_mul]
    rfl
  have hpos (X : positive a b) (u : U) : e (j (X : Mat) * u) = 0 := by
    rw [hmul]
    change (ev.comp (R (j (X : Mat)))).comp (R u) = _
    rw [hpositive X, LinearMap.zero_comp]
  have hrest : e (positiveTraceSquare hab) = 0 := by
    simp only [positiveTraceSquare, map_nsmul, map_add, map_sum, hpos, add_zero,
      Finset.sum_const_zero, nsmul_zero]
  have hsq : e (j (splitElement a b) ^ 2) = x ^ 2 • ev := by
    rw [pow_two, hmul, hsplit, LinearMap.smul_comp]
    change x • e (j (splitElement a b)) = _
    rw [hsplit, smul_smul, pow_two]
  have hCas := rankOneMatrixCasimirProjection hab
  unfold RankOneMatrixCasimirProjectionStatement at hCas
  rw [hCas, card_middle_add_one hab]
  simp only [map_add, map_sub, map_smul, map_nsmul, hsq, hsplit, hlevi, hrest, add_zero]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, ← sub_smul, ← add_smul,
    traceSquareEvaluationScalar]

/-- The Casimir polynomial on the affine line `h + t * I` of split eigenvalues. -/
def imaginaryTraceSquarePolynomial (n : ℕ) (h levi : ℂ) : Polynomial ℂ :=
  C (-(1 / 2 : ℂ)) * X ^ 2 +
    (C ((h - ((n - 1 : ℕ) : ℂ)) * Complex.I) * X + C (traceSquareEvaluationScalar n h levi))

theorem imaginaryTraceSquarePolynomial_natDegree (n : ℕ) (h levi : ℂ) :
    (imaginaryTraceSquarePolynomial n h levi).natDegree = 2 := by
  let c : ℂ := (h - ((n - 1 : ℕ) : ℂ)) * Complex.I
  have hlin : (C c * X + C (traceSquareEvaluationScalar n h levi)).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le
      ((natDegree_C_mul_le _ _).trans (le_of_eq natDegree_X))
      (by simp)
  have hquad : (C (-(1 / 2 : ℂ)) * X ^ 2).natDegree = 2 :=
    natDegree_C_mul_X_pow _ _ (by norm_num)
  unfold imaginaryTraceSquarePolynomial
  rw [natDegree_add_eq_left_of_natDegree_lt, hquad]
  exact hlin.trans_lt (by omega)

theorem imaginaryTraceSquarePolynomial_eval (n : ℕ) (h levi t : ℂ) :
    (imaginaryTraceSquarePolynomial n h levi).eval t =
      traceSquareEvaluationScalar n (h + t * Complex.I) levi := by
  simp only [imaginaryTraceSquarePolynomial, eval_add, eval_mul, eval_C, eval_pow, eval_X,
    traceSquareEvaluationScalar, add_sq, mul_pow, Complex.I_sq]
  ring

/-- A nonzero evaluation with split parameter `h + t * I` and a fixed Levi scalar
determines any scalar action of the Casimir by a quadratic polynomial in `t`. -/
def RankOneMatrixCasimirEvaluationStatement (R : U →ₐ[ℂ] Module.End ℂ V) (ev : V →ₗ[ℂ] W)
    (a b : Fin n) (h levi t : ℂ) : Prop :=
  a ≠ b → ev ≠ 0 →
  (∀ X : positive a b, ev.comp (R (j (X : Mat))) = 0) →
  ev.comp (R (j (splitElement a b))) = (h + t * Complex.I) • ev →
  ev.comp (R (leviTraceSquare a b)) = levi • ev →
  (imaginaryTraceSquarePolynomial n h levi).natDegree = 2 ∧
    ∀ c : ℂ, R (traceSquare n) = c • 1 → (imaginaryTraceSquarePolynomial n h levi).eval t = c

theorem rankOneMatrixCasimirEvaluation (R : U →ₐ[ℂ] Module.End ℂ V) (ev : V →ₗ[ℂ] W)
    (a b : Fin n) (h levi t : ℂ) : RankOneMatrixCasimirEvaluationStatement R ev a b h levi t := by
  intro hab hev hpositive hsplit hlevi
  refine ⟨imaginaryTraceSquarePolynomial_natDegree n h levi, fun c hc => ?_⟩
  have hval := traceSquare_eval_of_covariance hab R ev (h + t * Complex.I) levi
    hpositive hsplit hlevi
  rw [hc, LinearMap.comp_smul, Module.End.one_eq_id, LinearMap.comp_id] at hval
  rw [imaginaryTraceSquarePolynomial_eval]
  exact smul_left_injective ℂ hev hval.symm

end Langlands.Algebra.RankOneMatrix
