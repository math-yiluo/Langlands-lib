import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # The chain rule for quadratic differential operators on polynomials -/

noncomputable section

open Finset MvPolynomial

namespace Langlands.RealReductive.UnitaryCasimir

variable {k A σ δ : Type*} [CommRing k] [CommRing A] [Algebra k A] [Fintype σ]

/-- The chain rule for a derivation after polynomial substitution. -/
theorem derivation_aeval_eq_sum (D : Derivation k A A) (x : σ → A) (P : MvPolynomial σ k) :
    D (aeval x P) = ∑ a, aeval x (pderiv a P) * D (x a) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ, add_mul, sum_add_distrib]
  | mul_X P i hP =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hP, map_add]
    calc
      _ = ∑ a, (aeval x P * (if i = a then 1 else 0) * D (x a) +
          aeval x (pderiv a P) * D (x a) * x i) := by
        simp [mul_sum, sum_add_distrib, mul_ite, mul_comm]
      _ = _ := by
        apply sum_congr rfl
        intro a _
        by_cases h : i = a <;> simp [pderiv_X, h] <;> ring

variable [Fintype δ]

/-- A weighted sum of squares of derivations. -/
def quadraticDerivation (D : δ → Derivation k A A) (w : δ → A) (h : A) : A :=
  ∑ d, w d * D d (D d h)

/-- The product of two first derivatives, with polynomial substitution in the left input. -/
theorem sum_weighted_derivation_aeval_mul (D : δ → Derivation k A A) (w : δ → A)
    (x : σ → A) (P : MvPolynomial σ k) (h : A) :
    (∑ d, w d * (D d (aeval x P) * D d h)) =
      ∑ a, aeval x (pderiv a P) * (∑ d, w d * (D d (x a) * D d h)) := by
  simp only [derivation_aeval_eq_sum, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- A weighted sum of squares is determined after polynomial substitution by its values on the
inputs and the pairwise weighted products of their first derivatives. -/
theorem sum_weighted_derivation_sq_aeval (D : δ → Derivation k A A) (w : δ → A)
    (x : σ → A) (P : MvPolynomial σ k) :
    quadraticDerivation D w (aeval x P) =
      (∑ a, aeval x (pderiv a P) * quadraticDerivation D w (x a)) +
        ∑ a, ∑ b, aeval x (pderiv b (pderiv a P)) * (∑ d, w d * (D d (x a) * D d (x b))) := by
  have h (d : δ) : D d (D d (aeval x P)) =
      (∑ a, aeval x (pderiv a P) * D d (D d (x a))) +
        ∑ a, ∑ b, aeval x (pderiv b (pderiv a P)) * (D d (x a) * D d (x b)) := by
    rw [derivation_aeval_eq_sum (D d) x P, map_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      derivation_aeval_eq_sum (D d) x (pderiv a P), mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  simp only [quadraticDerivation, h, mul_add, sum_add_distrib, mul_sum]
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Langlands.RealReductive.UnitaryCasimir
