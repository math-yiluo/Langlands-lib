import Langlands.AbelianVariety.FiniteField.FrobeniusTateWeilPolynomial
import Langlands.Cohomology.Weights.WeilNumberArithmetic
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # Rational Weil polynomials for powers of Tate Frobenius -/

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial
open scoped TensorProduct

namespace Langlands.AbelianScheme

open Cohomology.Weights

universe u

variable {k : Type u} [Field k] [Finite k]
  (A : AbelianScheme (Spec (.of k)))

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- A positive power of scheme Frobenius on the rational prime Tate module
has a separable rational annihilator whose complex roots have Weil weight one
for the cardinality raised to that power. -/
def rationalTateFrobeniusPowWeilPolynomial (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (hn : 0 < n) :
    {Q : ℚ[X] // Q.Monic ∧ Q.Separable ∧ aeval ((rationalTateFrobenius A ℓ) ^ n) Q = 0 ∧
      ∀ z : ℂ, aeval z Q = 0 → Cohomology.Weights.IsWeilNumber (Nat.card k ^ n) 1 z} := by
  let := (homFiniteFreeField k A A).2
  let : Module.Finite ℚ (Hom0 A A) :=
    inferInstanceAs (Module.Finite ℚ (ℚ ⊗[ℤ] (A ⟶ A)))
  let : Module.Finite ℚ (End0 A) := Module.Finite.equiv
    (CategoryTheory.End.linearEquiv (R := ℚ) (X := Rationalization.of A)).symm
  let B : Type u := ↥(frobeniusAlgebra A)
  let : Module.Finite ℚ B := Module.Finite.of_injective
    (frobeniusAlgebraInclusion A).toLinearMap (frobeniusAlgebraInclusion_injective A)
  let : Module.Free ℚ B := Module.Free.of_divisionRing ℚ B
  let x : B := frobeniusAlgebraGenerator A
  let Q := minpoly ℚ (x ^ n)
  have hInt : IsIntegral ℚ (x ^ n) := IsIntegral.of_finite ℚ _
  have hSep : Q.Separable := by
    apply PerfectField.separable_iff_squarefree.mpr
    apply IsRadical.squarefree (minpoly.ne_zero hInt)
    intro m p hp
    apply minpoly.dvd ℚ (x ^ n)
    obtain ⟨f, hf⟩ := hp
    have hnil : (aeval (x ^ n) p) ^ m = 0 := by
      rw [← map_pow, hf, map_mul, minpoly.aeval ℚ (x ^ n), zero_mul]
    exact IsNilpotent.eq_zero ⟨m, hnil⟩
  let ρ := (Tate.PrimeAdic.rationalEndAction (Scheme.specAlgebraicClosure k) ℓ A).comp
    (frobeniusAlgebraInclusion A)
  have hρ : ρ x = rationalTateFrobenius A ℓ :=
    rationalTateIntegralEndAction_apply ℓ (fieldFrobenius A)
  refine ⟨Q, minpoly.monic hInt, hSep, ?_, ?_⟩
  · rw [← hρ, ← map_pow]
    exact minpoly.aeval_algHom ℚ ρ (x ^ n)
  · let f : Module.End ℚ B := Algebra.lmul ℚ B x
    let fₙ : Module.End ℚ B := f ^ n
    let F := f.baseChange ℂ
    have hdiv : Q ∣ LinearMap.charpoly (M := B) fₙ := by
      apply minpoly.dvd ℚ (x ^ n)
      apply Algebra.lmul_injective (R := ℚ)
      rw [map_zero, ← aeval_algHom_apply, map_pow]
      exact LinearMap.aeval_self_charpoly (M := B) fₙ
    intro z hz
    have hroot := aeval_eq_zero_of_dvd_aeval_eq_zero hdiv hz
    have hspec : z ∈ spectrum ℂ (F ^ n) := by
      apply (Module.End.mem_spectrum_iff_isRoot_charpoly _ _).mpr
      rw [show F ^ n = fₙ.baseChange ℂ from (LinearMap.baseChange_pow ℚ ℂ B f n).symm,
        LinearMap.charpoly_baseChange (M := B) fₙ ℂ, IsRoot, eval_map_algebraMap]
      exact hroot
    rw [spectrum.map_pow_of_pos F hn] at hspec
    obtain ⟨y, hy, rfl⟩ := hspec
    let Φ := (Module.End.baseChangeHom ℚ ℂ B).comp (Algebra.lmul ℚ B)
    have hFY : aeval F (frobeniusMinimalPolynomial A) = 0 := by
      change aeval (Φ x) (minpoly ℚ x) = 0
      exact minpoly.aeval_algHom ℚ Φ x
    have hFy := Module.End.HasEigenvalue.exists_hasEigenvector
      (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hy)
    obtain ⟨v, hv⟩ := hFy
    have hFmap : aeval F ((frobeniusMinimalPolynomial A).map (algebraMap ℚ ℂ)) = 0 := by
      rw [← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℚ ℂ _).symm]
      exact hFY
    have hy' := Module.End.aeval_apply_of_hasEigenvector
      (p := (frobeniusMinimalPolynomial A).map (algebraMap ℚ ℂ)) hv
    rw [hFmap, LinearMap.zero_apply, eval_map_algebraMap] at hy'
    exact (isWeilNumber_of_aeval_frobeniusMinimalPolynomial A y
      ((smul_eq_zero.mp hy'.symm).resolve_right hv.2)).pow n

end Langlands.AbelianScheme
