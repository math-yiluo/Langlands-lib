import Langlands.AbelianVariety.FiniteField.FrobeniusTateWeilPolynomial
import Langlands.Cohomology.Weights.WeilNumberArithmetic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Weil weights of powers of rational Tate Frobenius -/

open CategoryTheory AlgebraicGeometry Polynomial
open scoped TensorProduct

namespace Langlands.AbelianScheme

open Cohomology.Weights

variable {k : Type*} [Field k] [Finite k]
  (A : AbelianScheme (Spec (.of k)))

/-- A power of scheme Frobenius on the complex scalar extension of the rational
prime Tate module, for the chosen embedding of the adic coefficient field. -/
noncomputable def complexRationalTateFrobeniusPow
    (ℓ : ℕ) [Fact ℓ.Prime] [Algebra ℚ_[ℓ] ℂ] (n : ℕ) :
    Module.End ℂ (ℂ ⊗[ℚ_[ℓ]] Tate.PrimeAdic.Rational A (Scheme.specAlgebraicClosure k) ℓ) :=
  ((rationalTateFrobenius A ℓ) ^ n).baseChange ℂ

set_option maxHeartbeats 800000 in
/-- For a prime invertible in `k`, a positive power of scheme Frobenius on
the rational Tate module is semisimple after complex scalar extension.
Its eigenvalues have weight one for the cardinality raised to that power. -/
theorem rationalTateFrobenius_pow_isSemisimple_and_hasWeilEigenvalues
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) [Algebra ℚ_[ℓ] ℂ]
    {n : ℕ} (hn : 0 < n) :
    let T := complexRationalTateFrobeniusPow A ℓ n
    T.IsSemisimple ∧ ∀ z,
      T.HasEigenvalue z → Cohomology.Weights.IsWeilNumber (Nat.card k ^ n) 1 z := by
  obtain ⟨g, hg⟩ := exists_hasRelativeDimension_of_field A
  let := rationalTateAtClosure_finite hg hℓ
  obtain ⟨P, _, hPsep, hPT, hPweil⟩ := rationalTateFrobeniusWeilPolynomial A ℓ
  let T : Module.End ℂ _ := (rationalTateFrobenius A ℓ).baseChange ℂ
  let Φ := (Module.End.baseChangeHom ℚ_[ℓ] ℂ
    (Tate.PrimeAdic.Rational A (Scheme.specAlgebraicClosure k) ℓ)).restrictScalars ℚ
  have hPT' : aeval T P = 0 := by
    change aeval (Φ (rationalTateFrobenius A ℓ)) P = 0
    rw [aeval_algHom_apply, hPT, map_zero]
  have hPT'' : aeval T (P.map (algebraMap ℚ ℂ)) = 0 := by
    rw [← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℚ ℂ _).symm]
    exact hPT'
  simp only [complexRationalTateFrobeniusPow, LinearMap.baseChange_pow]
  refine ⟨(Module.End.isSemisimple_of_squarefree_aeval_eq_zero hPsep.map.squarefree hPT'').pow n,
    fun z hz => ?_⟩
  have hz' := hz.mem_spectrum
  rw [spectrum.map_pow_of_pos T hn] at hz'
  obtain ⟨x, hx, rfl⟩ := hz'
  obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector
    (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hx)
  have hg := Module.End.aeval_apply_of_hasEigenvector (p := P.map (algebraMap ℚ ℂ)) hv
  rw [hPT'', LinearMap.zero_apply, eval_map_algebraMap] at hg
  exact (hPweil x ((smul_eq_zero.mp hg.symm).resolve_right hv.2)).pow n

end Langlands.AbelianScheme
