import Langlands.Shimura.Unitary.HarrisUnitaryCoefficientContinuity
import Langlands.Shimura.Unitary.HarrisUnitaryProductTest
import Langlands.Shimura.Unitary.HarrisUnitaryTestCohomology
import Mathlib.RepresentationTheory.Character

/-!
# Relative cohomology from the Harris unitary product test

The character of a finite-dimensional complementary coefficient type is the
sum of its diagonal matrix coefficients. Its product with the distinguished
Euler–Poincaré test detects relative Lie algebra cohomology.
-/

noncomputable section

open MeasureTheory Langlands.Archimedean Langlands.Analysis.OperatorIdeals
  Langlands.Shimura.ClozelRealPlace
open scoped CompactlySupported InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura

attribute [local instance] complexGroup_borelSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

set_option hygiene false in
local notation "G₀" => (harrisArchimedeanInvolution n I d).unitary
set_option hygiene false in
local notation "G₁" => (noncompactInvolution n).unitary
set_option hygiene false in
local notation "Kc" => harrisFactorComplement n d

variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ξK : Representation ℂ G₀ W}
  {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W}
  (M : Subrepresentation (harrisFactorComplementRep ξK))

/-- The complementary coefficient character is continuous under the differential condition. -/
theorem IsHarrisUnitaryDifferential.continuous_complementCharacter
    (hξ : IsHarrisUnitaryDifferential ξK ξ) : Continuous M.toRepresentation.character := by
  let b := Module.finBasis ℂ M.toSubmodule
  have htrace (c : Kc) : M.toRepresentation.character c =
      ∑ j, b.coord j (M.toRepresentation c (b j)) := by
    rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ b]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Module.Basis.coord_apply]
  exact (continuous_finsetSum _ fun j _ =>
    hξ.continuous_complementMatrixCoefficient M (b.coord j) (b j)).congr fun c => (htrace c).symm

/-- Multiply the distinguished-place test by the character of the complementary type. -/
def harrisUnitaryCoefficientProductTest (hξ : IsHarrisUnitaryDifferential ξK ξ)
    (f : C_c(G₁, ℂ)) : C_c(G₀, ℂ) :=
  harrisUnitaryProductTest f (hξ.continuous_complementCharacter M)

@[simp]
theorem harrisUnitaryCoefficientProductTest_apply_product (hξ : IsHarrisUnitaryDifferential ξK ξ)
    (f : C_c(G₁, ℂ)) (p : G₁ × Kc) :
    harrisUnitaryCoefficientProductTest M hξ f (harrisUnitaryProductEquiv p) =
      f p.1 * M.toRepresentation.character p.2 :=
  harrisUnitaryProductTest_apply_product f (hξ.continuous_complementCharacter M) p

section Trace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {σ : G₀ →* E →L[ℂ] E} [MeasurableSpace Kc] [BorelSpace Kc]
  [MeasurableSpace G₀] [BorelSpace G₀] (ν : Measure Kc)
  [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.IsInvInvariant]
  (μU : Measure G₁) [μU.IsHaarMeasure]

set_option hygiene false in
local notation "V" => (harrisUnitaryFinite σ).toSubmodule

set_option maxHeartbeats 650000 in
/-- A nonzero trace of the coefficient product test detects nonzero relative cohomology. -/
theorem exists_nontrivial_harrisUnitaryTensorCohomology_of_hasTrace_productTest
    (hσ : IsContinuousRepresentation σ) (hu : ∀ (g : G₀) v w, ⟪σ g v, σ g w⟫_ℂ = ⟪v, w⟫_ℂ)
    (hirr : IsTopologicallyIrreducible σ)
    (πV : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hGK : (harrisUnitaryPair n I d).IsGKModule (harrisUnitaryFinite σ).toRepresentation πV)
    (hd : ∀ (c : ℝ → G₀) (X : HarrisUnitaryLieAlgebra n I),
      IsHarrisUnitaryTangent c X → ∀ v : V,
        HasDerivAt (fun t => σ (c t) (v : E)) (πV X v : E) 0)
    (hξ : IsHarrisUnitaryDifferential ξK ξ) (hirrξ : IsIrreducibleLieRepresentation ξ)
    (hM : IsAtom M)
    {κ : Fin n → ℤ} {μG : Measure (ComplexGroup n)} {φ : ComplexGroup n → ℂ} (f : C_c(G₁, ℂ))
    (hpair : IsNoncompactPlaceTestPair κ (harrisFactorMultiplicityK M)
      (harrisFactorMultiplicityLie M hξ) μG μU φ f)
    {t : ℂ} (ht : HasTrace σ (harrisUnitaryProductHaar μU ν)
      (harrisUnitaryCoefficientProductTest M hξ f) 1 t) (ht₀ : t ≠ 0) :
    ∃ i ≤ 2 * (n - 1), Nontrivial
      (harrisUnitaryTensorCohomology (harrisUnitaryFinite σ).toRepresentation πV ξK ξ i) := by
  obtain ⟨Y, Z, htc, htr, hY, hZ⟩ := exists_factorTestOperators_of_hasTrace_productTest
    hσ μU ν hu f (hξ.continuous_complementCharacter M) ht
  exact exists_nontrivial_harrisUnitaryTensorCohomology_of_characterIntegral ν μU
    hσ hu hirr πV hGK hd hξ hirrξ hM (hξ.continuous_complementMatrixCoefficient M)
    f hpair Y Z hY hZ htc (fun hz => ht₀ (htr.symm.trans hz))

end Trace

end Langlands.Shimura
