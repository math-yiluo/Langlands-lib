import Langlands.Automorphic.DivisionMemberGammaFactor
import Langlands.Representation.RankinSelberg.PairFactors
import Mathlib.Algebra.Polynomial.Reverse

/-! # Orders of the rational gamma factors at the spectral origin -/

noncomputable section

open Polynomial
open scoped BigOperators

namespace Langlands.Automorphic.DivisionHeckeClass

open RankinSelberg LocalFactor

/-- The order defined with the reduced numerator and denominator is additive on products. -/
theorem orderAtZero_mul {R S : RatFunc ℂ} (hR : R ≠ 0) (hS : S ≠ 0) :
    orderAtZero (R * S) = orderAtZero R + orderAtZero S := by
  have h := congrArg (fun p : ℂ[X] => (p.natTrailingDegree : ℤ)) (RatFunc.num_denom_mul R S)
  simp only [natTrailingDegree_mul (RatFunc.num_ne_zero (mul_ne_zero hR hS))
      (mul_ne_zero (RatFunc.denom_ne_zero _) (RatFunc.denom_ne_zero _)),
    natTrailingDegree_mul (RatFunc.denom_ne_zero R) (RatFunc.denom_ne_zero S),
    natTrailingDegree_mul (mul_ne_zero (RatFunc.num_ne_zero hR) (RatFunc.num_ne_zero hS))
      (RatFunc.denom_ne_zero (R * S)),
    natTrailingDegree_mul (RatFunc.num_ne_zero hR) (RatFunc.num_ne_zero hS), Nat.cast_add] at h
  unfold orderAtZero
  omega

@[simp] theorem orderAtZero_one : orderAtZero (1 : RatFunc ℂ) = 0 := by
  simp [orderAtZero]

@[simp] theorem orderAtZero_C (c : ℂ) : orderAtZero (RatFunc.C c) = 0 := by
  simp [orderAtZero]

@[simp] theorem orderAtZero_X : orderAtZero (RatFunc.X : RatFunc ℂ) = 1 := by
  simp [orderAtZero]

/-- In a nonzero product of finitely many rational functions the individual orders add. -/
theorem orderAtZero_prod {ι : Type*} (I : Finset ι) (G : ι → RatFunc ℂ)
    (hG : ∀ i ∈ I, G i ≠ 0) : orderAtZero (∏ i ∈ I, G i) = ∑ i ∈ I, orderAtZero (G i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    have htail j (hj : j ∈ I) := hG j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      orderAtZero_mul (hG i (Finset.mem_insert_self i I)) (Finset.prod_ne_zero_iff.mpr htail), ih htail]

private theorem orderAtZero_inv {R : RatFunc ℂ} (hR : R ≠ 0) :
    orderAtZero R⁻¹ = -orderAtZero R := by
  have h := orderAtZero_mul hR (inv_ne_zero hR)
  rw [mul_inv_cancel₀ hR, orderAtZero_one] at h
  omega

private theorem orderAtZero_div {R S : RatFunc ℂ} (hR : R ≠ 0) (hS : S ≠ 0) :
    orderAtZero (R / S) = orderAtZero R - orderAtZero S := by
  rw [div_eq_mul_inv, orderAtZero_mul hR (inv_ne_zero hS), orderAtZero_inv hS, sub_eq_add_neg]

private theorem orderAtZero_pow {R : RatFunc ℂ} (hR : R ≠ 0) (n : ℕ) :
    orderAtZero (R ^ n) = n * orderAtZero R := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, orderAtZero_mul (pow_ne_zero _ hR) hR, ih, Nat.cast_succ, add_mul, one_mul]

private theorem orderAtZero_zpow {R : RatFunc ℂ} (hR : R ≠ 0) (m : ℤ) :
    orderAtZero (R ^ m) = m * orderAtZero R := by
  cases m with
  | ofNat n => exact orderAtZero_pow hR n
  | negSucc n =>
    rw [Int.negSucc_eq, zpow_neg, orderAtZero_inv (zpow_ne_zero _ hR),
      ← show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by simp, zpow_natCast,
      orderAtZero_pow hR, neg_mul]

private theorem orderAtZero_polynomial (P : ℂ[X]) :
    orderAtZero (algebraMap ℂ[X] (RatFunc ℂ) P) = (P.natTrailingDegree : ℤ) := by
  simp [orderAtZero]

private theorem reflection_eq_reverse (δ : ℂˣ) (P : ℂ[X]) :
    aeval (RationalReflection.reflectedVariable δ) P =
      algebraMap ℂ[X] (RatFunc ℂ) (P.comp (C (δ : ℂ) * X)).reverse / RatFunc.X ^ P.natDegree := by
  let Q := P.comp (C (δ : ℂ) * X)
  have hQ : Q.natDegree = P.natDegree := by
    rw [show Q = P.comp (C (δ : ℂ) * X) from rfl, natDegree_comp,
      natDegree_C_mul_X _ δ.ne_zero, mul_one]
  let : Invertible ((RatFunc.X : RatFunc ℂ)⁻¹) := invertibleOfNonzero (inv_ne_zero RatFunc.X_ne_zero)
  have h := eval₂_reverse_mul_pow (algebraMap ℂ (RatFunc ℂ)) (RatFunc.X : RatFunc ℂ)⁻¹ Q
  rw [invOf_eq_inv, inv_inv, hQ] at h
  have heval : eval₂ (algebraMap ℂ (RatFunc ℂ)) (RatFunc.X : RatFunc ℂ)⁻¹ Q =
      aeval (RationalReflection.reflectedVariable δ) P := by
    simp only [Q, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X,
      RationalReflection.reflectedVariable, div_eq_mul_inv, aeval_def]
  rw [heval, inv_pow, ← div_eq_mul_inv] at h
  simpa only [Q, ← aeval_def, RatFunc.aeval_X_left_eq_algebraMap] using h.symm

private theorem orderAtZero_reflection (δ : ℂˣ) {D : ℂ[X]} (hD : D ≠ 0) :
    orderAtZero (aeval (RationalReflection.reflectedVariable δ) D) = -(D.natDegree : ℤ) := by
  have hR : aeval (RationalReflection.reflectedVariable δ) D ≠ 0 := by
    rw [← RationalReflection.subst_polynomial]
    exact (map_ne_zero_iff _ (RationalReflection.equiv δ).injective).mpr
      (RatFunc.algebraMap_ne_zero hD)
  rw [reflection_eq_reverse] at hR ⊢
  rw [orderAtZero_div (fun h => hR (by rw [h, zero_div])) (pow_ne_zero _ RatFunc.X_ne_zero),
    orderAtZero_polynomial, natTrailingDegree_reverse, orderAtZero_pow RatFunc.X_ne_zero,
    orderAtZero_X]
  simp

/-- A normalized forward polynomial contributes order zero, and the degree of the
reflected dual polynomial adds to the monomial exponent. -/
theorem orderAtZero_rationalGammaExpression (δ c : ℂˣ) (m : ℤ) (P D : ℂ[X])
    (hP : P.coeff 0 = 1) (hD : D ≠ 0) :
    orderAtZero (rationalGammaExpression δ c m P D) = m + D.natDegree := by
  have hP0 : P ≠ 0 := by
    intro h
    simp [h] at hP
  have hR : aeval (RationalReflection.reflectedVariable δ) D ≠ 0 := by
    rw [← RationalReflection.subst_polynomial]
    exact (map_ne_zero_iff _ (RationalReflection.equiv δ).injective).mpr
      (RatFunc.algebraMap_ne_zero hD)
  have hM : (rationalEpsilonMonomial c m : RatFunc ℂ) ≠ 0 := (rationalEpsilonMonomial c m).ne_zero
  rw [rationalGammaExpression, orderAtZero_div (mul_ne_zero hM (RatFunc.algebraMap_ne_zero hP0)) hR,
    orderAtZero_mul hM (RatFunc.algebraMap_ne_zero hP0), orderAtZero_reflection δ hD,
    orderAtZero_polynomial, natTrailingDegree_eq_zero.mpr (Or.inr (by rw [hP]; exact one_ne_zero)),
    coe_rationalEpsilonMonomial]
  change orderAtZero (RatFunc.C (c : ℂ) * RatFunc.X ^ m) + (0 : ℤ) - _ = _
  rw [orderAtZero_mul ((_root_.map_ne_zero RatFunc.C).mpr c.ne_zero)
      (zpow_ne_zero _ RatFunc.X_ne_zero),
    orderAtZero_C, orderAtZero_zpow RatFunc.X_ne_zero, orderAtZero_X]
  ring

end Langlands.Automorphic.DivisionHeckeClass
