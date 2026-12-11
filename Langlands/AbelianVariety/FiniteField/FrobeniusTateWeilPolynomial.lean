import Langlands.AbelianVariety.FiniteField.FrobeniusWeilProof
import Langlands.AbelianVariety.FiniteField.RationalFrobeniusIntertwiners
import Langlands.Cohomology.Weights.Polynomial

/-! # A Weil polynomial annihilating the rational prime Tate Frobenius -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsAbelianVariety Polynomial
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000

universe u

namespace Langlands.AbelianScheme

open Langlands.AbelianVariety Langlands.AbelianVariety.FrobeniusWeil

variable {k : Type u} [Field k] [Finite k]
  (A : AbelianScheme (Spec (.of k)))

private instance : IsAbelianVariety A.X :=
  (isAbelianVariety_iff_geometricallyConnected A.X).mpr
    ⟨A.proper, A.smooth, A.geometricallyConnected⟩

omit [Finite k] in
private theorem finiteEnd0 : Module.Finite ℚ (End0 A) := by
  let := (homFiniteFreeField k A A).2
  let : Module.Finite ℚ (Hom0 A A) :=
    inferInstanceAs (Module.Finite ℚ (ℚ ⊗[ℤ] (A ⟶ A)))
  exact Module.Finite.equiv
    (CategoryTheory.End.linearEquiv (R := ℚ) (X := Rationalization.of A)).symm

/-- The two rational endomorphism algebras give the same minimal polynomial
for Frobenius, by the injective maps into abelian-scheme endomorphisms. -/
theorem frobeniusMinimalPolynomial_eq_minpoly_frobenius0 :
    frobeniusMinimalPolynomial A = minpoly ℚ (frobenius0 A.X) := by
  unfold frobeniusMinimalPolynomial
  calc
    minpoly ℚ (frobeniusAlgebraGenerator A) =
        minpoly ℚ (frobeniusAlgebraInclusion A (frobeniusAlgebraGenerator A)) :=
      (minpoly.algHom_eq (frobeniusAlgebraInclusion A) (frobeniusAlgebraInclusion_injective A)
        (frobeniusAlgebraGenerator A)).symm
    _ = minpoly ℚ (end0ToAbelianScheme A.X (frobenius0 A.X)) := by
      rw [frobeniusAlgebraInclusion_generator, end0ToAbelianScheme_frobenius0]
      rfl
    _ = _ := minpoly.algHom_eq (end0ToAbelianScheme A.X)
      (end0ToAbelianScheme_injective A.X) (frobenius0 A.X)

open Cohomology.Weights

/-- Every complex root of the rational Frobenius polynomial is a Weil
number of weight one for the cardinality of the ground field. -/
theorem isWeilNumber_of_aeval_frobeniusMinimalPolynomial
    (z : ℂ) (hz : aeval z (frobeniusMinimalPolynomial A) = 0) :
    Cohomology.Weights.IsWeilNumber (Nat.card k) 1 z := by
  rw [frobeniusMinimalPolynomial_eq_minpoly_frobenius0] at hz
  have h := (_root_.isWeilNumber_iff.mp (abelianVarietyFrobeniusWeil k A.X z hz).2)
  refine ⟨h.1.isAlgebraic, fun y hy => ?_⟩
  have hy' : y ∈ (minpoly ℚ z).aroots ℂ :=
    mem_aroots.mpr ⟨minpoly.ne_zero h.1, hy⟩
  simpa only [HasComplexWeight, radius, Int.cast_one] using h.2 y hy'

/-- A monic separable rational polynomial annihilating rational prime
Tate Frobenius whose complex roots all have Weil weight one. -/
def rationalTateFrobeniusWeilPolynomial (ℓ : ℕ) [Fact ℓ.Prime] :
    {P : ℚ[X] // P.Monic ∧ P.Separable ∧ aeval (rationalTateFrobenius A ℓ) P = 0 ∧
      ∀ z : ℂ, aeval z P = 0 → Cohomology.Weights.IsWeilNumber (Nat.card k) 1 z} := by
  letI := finiteEnd0 A
  have hgen : IsIntegral ℚ (frobeniusAlgebraGenerator A) :=
    (isIntegral_algHom_iff (frobeniusAlgebraInclusion A)
      (frobeniusAlgebraInclusion_injective A)).mp (IsIntegral.of_finite ℚ _)
  exact ⟨frobeniusMinimalPolynomial A, minpoly.monic hgen,
    frobeniusMinimalPolynomial_separable A, aeval_rationalTateFrobenius_frobeniusMinimalPolynomial A ℓ,
    isWeilNumber_of_aeval_frobeniusMinimalPolynomial A⟩

end Langlands.AbelianScheme
