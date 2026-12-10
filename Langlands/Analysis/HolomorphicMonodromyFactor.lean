import Langlands.Algebra.NilpotentBinomialPower
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # Holomorphic powers of a monodromy block -/

noncomputable section

open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Analysis

open Langlands.Algebra

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The complex power of a block with scalar part `χ` and normalized
nilpotent part `N`, using `Complex.log χ` for the scalar power. -/
def monodromyBlockPower (χ : ℂ) (N : A) (d : ℕ) (s : ℂ) : A :=
  Complex.exp (s * Complex.log χ) • nilpotentBinomialPower N d s

theorem monodromyBlockPower_add (χ : ℂ) {N : A} {d : ℕ} (hN : N ^ d = 0)
    (s t : ℂ) :
    monodromyBlockPower χ N d (s + t) =
      monodromyBlockPower χ N d s * monodromyBlockPower χ N d t := by
  simp only [monodromyBlockPower, add_mul, Complex.exp_add, nilpotentBinomialPower_add hN,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm (Complex.exp (t * Complex.log χ))]

@[simp] theorem monodromyBlockPower_zero (χ : ℂ) {N : A} {d : ℕ} (hN : N ^ d = 0) :
    monodromyBlockPower χ N d 0 = 1 := by
  simp [monodromyBlockPower, nilpotentBinomialPower_zero hN]

theorem monodromyBlockPower_one {χ : ℂ} (hχ : χ ≠ 0) {N : A} {d : ℕ} (hN : N ^ d = 0) :
    monodromyBlockPower χ N d 1 = χ • (1 + N) := by
  simp [monodromyBlockPower, Complex.exp_log hχ, nilpotentBinomialPower_one hN]

theorem monodromyBlockPower_mul_neg (χ : ℂ) {N : A} {d : ℕ} (hN : N ^ d = 0) (s : ℂ) :
    monodromyBlockPower χ N d s * monodromyBlockPower χ N d (-s) = 1 := by
  rw [← monodromyBlockPower_add χ hN, add_neg_cancel, monodromyBlockPower_zero χ hN]

theorem monodromyBlockPower_neg_mul (χ : ℂ) {N : A} {d : ℕ} (hN : N ^ d = 0) (s : ℂ) :
    monodromyBlockPower χ N d (-s) * monodromyBlockPower χ N d s = 1 := by
  rw [← monodromyBlockPower_add χ hN, neg_add_cancel, monodromyBlockPower_zero χ hN]

theorem commute_monodromyBlockPower (χ ψ : ℂ) {N M : A} (h : Commute N M)
    (d e : ℕ) (s t : ℂ) :
    Commute (monodromyBlockPower χ N d s) (monodromyBlockPower ψ M e t) :=
  ((commute_nilpotentBinomialPower h d e s t).smul_left _).smul_right _

section Normed

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

theorem differentiable_choose_complex (n : ℕ) :
    Differentiable ℂ (fun s : ℂ => Ring.choose s n) := by
  simpa only [Ring.choose_eq_smul, ← Polynomial.aeval_eq_smeval] using
    (descPochhammer ℤ n).differentiable_aeval.fun_const_smul ((n.factorial : ℂ)⁻¹)

theorem differentiable_nilpotentBinomialPower (N : B) (d : ℕ) :
    Differentiable ℂ (nilpotentBinomialPower (R := ℂ) N d) := by
  change Differentiable ℂ (fun s : ℂ => nilpotentBinomialPower N d s)
  simp only [nilpotentBinomialPower_eq_sum]
  exact Differentiable.fun_sum fun n _ => (differentiable_choose_complex n).smul_const (N ^ n)

theorem differentiable_monodromyBlockPower (χ : ℂ) (N : B) (d : ℕ) :
    Differentiable ℂ (monodromyBlockPower χ N d) :=
  (Complex.differentiable_exp.comp (differentiable_id.mul_const (Complex.log χ))).smul
    (differentiable_nilpotentBinomialPower N d)

end Normed

end Langlands.Analysis
