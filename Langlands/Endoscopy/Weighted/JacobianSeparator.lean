import Langlands.Ngo.ToralGenerators
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.Ring

/-! # Separating a point of a polynomial fibre by divided differences -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Ngo MvPolynomial Matrix

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] {n : ℕ}

/-- On the fibre over the value of `f` at `x`, the polynomial `H` takes the
Jacobian value at `x` and vanishes at every other point. -/
def JacobianSeparator (f : Fin n → MvPolynomial (Fin n) k) (x : Fin n → A)
    (H : MvPolynomial (Fin n) A) : Prop :=
  eval x H = aeval x (polynomialJacobian f) ∧
    ∀ y : Fin n → A, y ≠ x → (∀ i, aeval y (f i) = aeval x (f i)) → eval y H = 0

private theorem divided_row (x : Fin n → A) (p : MvPolynomial (Fin n) k) :
    ∃ g : Fin n → MvPolynomial (Fin n) A,
      (∀ y : Fin n → A, ∑ j, eval y (g j) * (y j - x j) = aeval y p - aeval x p) ∧
      ∀ j, eval x (g j) = aeval x (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨g, hg, dg⟩ := hp
    obtain ⟨h, hh, dh⟩ := hq
    refine ⟨fun j => g j + h j, fun y => ?_, fun j => ?_⟩
    · simp only [map_add, add_mul, Finset.sum_add_distrib, hg, hh]
      ring
    · rw [map_add, dg, dh, map_add, map_add]
  | mul_X p i hp =>
    obtain ⟨g, hg, dg⟩ := hp
    refine ⟨fun j => X i * g j + if j = i then C (aeval x p) else 0, fun y => ?_, fun j => ?_⟩
    · simp only [map_add, map_mul, eval_X, apply_ite (eval y), eval_C, map_zero,
        add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hg, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, aeval_X]
      ring
    · by_cases h : j = i
      · subst j
        simp only [↓reduceIte, map_add, eval_C, map_mul, eval_X, dg, pderiv_mul,
          pderiv_X_self, mul_one, aeval_X, mul_comm]
      · simp [h, pderiv_X_of_ne (Ne.symm h), dg, mul_comm]

/-- The determinant of the divided differences is a separator over a domain. -/
theorem jacobianSeparator_exists [IsDomain A] (f : Fin n → MvPolynomial (Fin n) k)
    (x : Fin n → A) : ∃ H, JacobianSeparator f x H := by
  choose g hg dg using fun i => divided_row x (f i)
  let M := Matrix.of g
  refine ⟨M.det, ?_, fun y hy he => ?_⟩
  · rw [RingHom.map_det, polynomialJacobian, AlgHom.map_det]
    congr 1
    ext i j : 1
    exact dg i j
  · rw [RingHom.map_det]
    by_contra h
    apply hy
    apply sub_eq_zero.mp
    apply Matrix.eq_zero_of_mulVec_eq_zero h
    funext i
    exact (hg i y).trans (sub_eq_zero.mpr (he i))

end Langlands.Endoscopy.Weighted
