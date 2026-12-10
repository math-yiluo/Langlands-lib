import Langlands.Analysis.CoordinateGermDifferentialOperators
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Differential pairing of coordinate polynomials

Applying the constant differential operator of a polynomial to another
polynomial and evaluating at zero gives the factorial pairing on monomials.
-/

open MvPolynomial
open scoped BigOperators Classical Nat

namespace Langlands.Analysis

noncomputable section

set_option autoImplicit false

variable {σ : Type*} [Fintype σ]

local notation "Coordinates" => σ → ℝ
local notation "Polynomials" => MvPolynomial σ ℂ

open private coordinateGermDerivative_coordinateGerm from
  Langlands.Analysis.CoordinateGermDifferentialOperators

private theorem coordinateGermDerivative_aeval
    (x : Coordinates) (i : σ) (Q : Polynomials) :
    coordinateGermDerivative x i (aeval (coordinateGerm x) Q) =
      aeval (coordinateGerm x) (pderiv i Q) := by
  have hC (a : ℂ) : aeval (coordinateGerm x) (C a : Polynomials) =
      algebraMap ℂ (SmoothComplexGerm x) a := aeval_C _ _
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [hC, pderiv_C, map_zero]
    exact (SmoothComplexGerm.directionalDerivative x (Pi.single i 1)).map_algebraMap a
  | add P Q hP hQ =>
    simp only [map_add, hP, hQ]
  | mul_X Q j hQ =>
    have hX : coordinateGermDerivative x i (coordinateGerm x j) =
        aeval (coordinateGerm x) (pderiv i (X j : Polynomials)) := by
      rw [pderiv_X, coordinateGermDerivative_coordinateGerm]
      by_cases h : i = j <;> simp [h, eq_comm]
    simp only [pderiv_mul, map_mul, map_add, aeval_X, ← hQ, ← hX]
    simpa only [coordinateGermDerivative, Derivation.coeFn_coe, smul_eq_mul,
      mul_comm, add_comm] using
      (SmoothComplexGerm.directionalDerivative x (Pi.single i 1)).leibniz
        (aeval (coordinateGerm x) Q) (coordinateGerm x j)

private theorem eval_algebraMap (x : Coordinates) (a : ℂ) :
    SmoothComplexGerm.eval x (algebraMap ℂ (SmoothComplexGerm x) a) = a := rfl

private theorem eval_aeval_coordinateGerm_zero (Q : Polynomials) :
    SmoothComplexGerm.eval (0 : Coordinates) (aeval (coordinateGerm 0) Q) = constantCoeff Q := by
  have h : (SmoothComplexGerm.eval (0 : Coordinates)).comp
      (aeval (coordinateGerm 0) : Polynomials →ₐ[ℂ] SmoothComplexGerm (0 : Coordinates)).toRingHom =
        constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [eval_algebraMap]
    · intro i
      simp [coordinateGerm]
  exact DFunLike.congr_fun h Q

private theorem eval_smul (x : Coordinates) (a : ℂ) (g : SmoothComplexGerm x) :
    SmoothComplexGerm.eval x (a • g) = a • SmoothComplexGerm.eval x g := by
  rw [Algebra.smul_def, map_mul, eval_algebraMap, smul_eq_mul]

/-- Apply the symbol `P` as a constant-coefficient differential operator
to the coordinate polynomial `Q` and evaluate at zero. -/
def coordinateGermPolynomialPairing : Polynomials →ₗ[ℂ] Polynomials →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ
    (fun P Q => SmoothComplexGerm.eval (0 : Coordinates)
      (coordinateGermDifferential 0 P (aeval (coordinateGerm 0) Q)))
    (by intros; simp only [map_add, LinearMap.add_apply])
    (by intros; simp only [map_smul, LinearMap.smul_apply, eval_smul])
    (by intros; simp only [map_add])
    (by intros; simp only [map_smul, eval_smul])

private theorem coordinateGermPolynomialPairing_X_mul (P Q : Polynomials) (i : σ) :
    coordinateGermPolynomialPairing (P * X i) Q =
      coordinateGermPolynomialPairing P (pderiv i Q) := by
  change SmoothComplexGerm.eval (0 : Coordinates)
      (coordinateGermDifferential 0 (P * X i) (aeval (coordinateGerm 0) Q)) = _
  rw [map_mul, coordinateGermDifferential_X, Module.End.mul_apply,
    coordinateGermDerivative_aeval]
  rfl

private theorem monomialPairing_step (a : σ →₀ ℕ) (i : σ)
    (ha : ∀ b : σ →₀ ℕ, coordinateGermPolynomialPairing (monomial a 1) (monomial b 1) =
      if a = b then ∏ j, ((a j)! : ℂ) else 0) (b : σ →₀ ℕ) :
    coordinateGermPolynomialPairing (monomial (Finsupp.single i 1 + a) 1) (monomial b 1) =
      if Finsupp.single i 1 + a = b then
        ∏ j, (((Finsupp.single i 1 + a : σ →₀ ℕ) j)! : ℂ) else 0 := by
  rw [monomial_single_add, pow_one, mul_comm, coordinateGermPolynomialPairing_X_mul,
    pderiv_monomial, one_mul]
  rw [show monomial (b - Finsupp.single i 1) (b i : ℂ) =
        (b i : ℂ) • monomial (b - Finsupp.single i 1) 1 by
      rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, ha]
  by_cases hb : b i = 0
  · have hne : Finsupp.single i 1 + a ≠ b := by
      intro he
      have h := DFunLike.congr_fun he i
      simp [hb] at h
    simp [hb, hne]
  · have hsum : Finsupp.single i 1 + (b - Finsupp.single i 1) = b := by
      ext j
      by_cases hj : j = i
      · subst j
        simpa using Nat.add_sub_of_le (Nat.one_le_iff_ne_zero.mpr hb)
      · simp [hj]
    have heq : Finsupp.single i 1 + a = b ↔ a = b - Finsupp.single i 1 := by
      exact ⟨fun h => add_left_cancel (h.trans hsum.symm),
        fun h => (congrArg (Finsupp.single i 1 + ·) h).trans hsum⟩
    by_cases h : a = b - Finsupp.single i 1
    · simp only [ite_eq_left h, ite_eq_left (heq.mpr h)]
      have hbi : b i = a i + 1 := by
        have he : Finsupp.single i 1 + a = b := heq.mpr h
        simpa [add_comm] using (DFunLike.congr_fun he i).symm
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hprod :
          ∏ j ∈ (Finset.univ.erase i), (((Finsupp.single i 1 + a : σ →₀ ℕ) j)! : ℂ) =
            ∏ j ∈ (Finset.univ.erase i), ((a j)! : ℂ) :=
        Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
      rw [hprod, Finsupp.add_apply, Finsupp.single_eq_same, Nat.add_comm 1,
        Nat.factorial_succ, Nat.cast_mul, hbi, smul_eq_mul, mul_assoc]
    · simp [h, heq]

/-- Different monomials pair to zero. A monomial paired with itself gives
the product of the factorials of its exponents. -/
theorem coordinateGermPolynomialPairing_monomial (a b : σ →₀ ℕ) :
    coordinateGermPolynomialPairing (monomial a 1) (monomial b 1) =
      if a = b then ∏ j, ((a j)! : ℂ) else 0 := by
  revert b
  refine Finsupp.induction a ?_ ?_
  · intro b
    change SmoothComplexGerm.eval (0 : Coordinates)
      (coordinateGermDifferential 0 (monomial 0 1) (aeval (coordinateGerm 0) (monomial b 1))) = _
    rw [monomial_zero', C_1, map_one, Module.End.one_apply, eval_aeval_coordinateGerm_zero,
      constantCoeff_monomial]
    simp [eq_comm]
  · intro i k a _ hk ha
    clear hk
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      rw [show Finsupp.single i (k + 1) + a =
        Finsupp.single i 1 + (Finsupp.single i k + a) by
          rw [← add_assoc, ← Finsupp.single_add, Nat.add_comm k 1]]
      exact monomialPairing_step _ i ih

end

end Langlands.Analysis
