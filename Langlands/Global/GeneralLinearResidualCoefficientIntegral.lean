import Langlands.Global.GeneralLinearResidualCoefficientJointSpan

/-! # Recovering cuspidal coefficients from compact tests of integrals -/
noncomputable section
open NumberField MeasureTheory Filter
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
namespace Langlands.Global.GeneralLinearResidual
open Automorphic Automorphic.DiscreteHeckeIsolation Langlands.CompactRepresentativeWeights
open Langlands.Analysis Langlands.FiniteVectors
open CuspidalPairPoles (IsTrivialOnSplitCentre)
attribute [local instance] cuspLeviTensorRationalGroup cuspLeviTensorContinuousGroup
  cuspLeviTensorSmoothGroup cuspLeviTensorStableGroup cuspLeviTensorFormsGroup
  cuspLeviTensorRealizationGroup blockCompactMeasurableSpace blockCompactBorelSpace
  blockCompactSecondCountable levelGroup levelMeasurable levelBorel

variable {F : Type} [Field F] [NumberField F] {r : ℕ}
local notation "n" => (r + 1)
local notation "A" => AdelicGL F n
local notation "K∞" => standardInfiniteCompact F n
variable (L : OpenSubgroup (FiniteAdelicGL F (r + 1))) [CompactSpace L]
local notation "μ" => compactProbabilityHaar L
local notation "ν" => compactProbabilityHaar K∞

/-- Reproduction by a weight at infinity is preserved upon adjoining a finite
level that fixes the function. -/
theorem levelCompactAverage_eq_self (w : C(standardInfiniteCompact F (r + 1), ℂ))
    {f : A → ℂ} (hf : Continuous f)
    (hL : ∀ (l : L) (g : A), f (g * AdelicGL.ofFinite F n l.val) = f g)
    (hw : ∀ g : A, (∫ k : K∞, w k * f (g * AdelicGL.ofInfinite F n k.val) ∂ν) = f g) :
    levelCompactAverage L w f = f := by
  funext g
  unfold levelCompactAverage
  rw [integral_prod _ (integrable_levelCompactAverage L w hf g)]
  simp only [levelCompactPoint, ← mul_assoc, hw, hL, integral_const, probReal_univ, one_smul]

variable [CompactSpace (AdeleQuotient F)] (S : CuspidalOperatorRealization F r)

/-- Each compact average is the average of a finite sum of translates, or a
linear combination of such averages, for the given cuspidal realization. -/
def HasCoefficientTests (f : A → ℂ) : Prop :=
  ∀ (J : OpenSubgroup (FiniteAdelicGL F n)) [CompactSpace J]
    (w : C(K∞, ℂ)), w ∈ finiteWeights →
      levelCompactAverage J w f ∈ projectedCoefficientSpan J S w

variable {S}

theorem HasCoefficientTests.of_mem {f : A → ℂ} (hf : f ∈ translatedCoefficientSpan S) :
    HasCoefficientTests S f := fun _ _ _ _ => Submodule.subset_span ⟨f, hf, rfl⟩

theorem HasCoefficientTests.smul (c : ℂ) {f : A → ℂ} (h : HasCoefficientTests S f) :
    HasCoefficientTests S (c • f) := by
  intro J _ w hw
  have he : levelCompactAverage J w (c • f) = c • levelCompactAverage J w f := by
    funext x
    simp only [levelCompactAverage, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => mul_left_comm _ _ _)
  rw [he]
  exact Submodule.smul_mem _ c (h J w hw)

/-- The translated coefficients may vary under the integral. Only product
integrability against compact tests is needed to interchange the integrations. -/
theorem HasCoefficientTests.integral (hS : IsTrivialOnSplitCentre S)
    {X : Type*} [MeasurableSpace X] (ρ : Measure X) [SFinite ρ] (u : X → A → ℂ)
    (hu : ∀ x, u x ∈ translatedCoefficientSpan S)
    (hint : ∀ (J : OpenSubgroup (FiniteAdelicGL F n)) [CompactSpace J]
      (w : C(K∞, ℂ)), w ∈ finiteWeights → ∀ g : A,
      Integrable (fun z : (J × K∞) × X => u z.2 (g * levelCompactPoint J z.1) * w z.1.2)
        (((compactProbabilityHaar J).prod ν).prod ρ)) :
    HasCoefficientTests S (fun g => ∫ x, u x g ∂ρ) := by
  intro J _ w hw
  let U (g : A) (z : (J × K∞) × X) := w z.1.2 * u z.2 (g * levelCompactPoint J z.1)
  have hi (g : A) : Integrable (U g) (((compactProbabilityHaar J).prod ν).prod ρ) := by
    refine (hint J w hw g).congr (Eventually.of_forall fun z => ?_)
    exact mul_comm _ _
  have he : levelCompactAverage J w (fun g => ∫ x, u x g ∂ρ) =
      (fun g => ∫ x, levelCompactAverage J w (u x) g ∂ρ) := by
    funext g
    simp only [levelCompactAverage, ← integral_const_mul]
    exact (integral_prod _ (hi g)).symm.trans (integral_prod_symm _ (hi g))
  rw [he]
  have := finiteDimensional_projectedCoefficientSpan J S hS w hw
  exact Langlands.Archimedean.InductionStages.integral_mem ρ (projectedCoefficientSpan J S w)
    (w := fun x => levelCompactAverage J w (u x))
    (fun x => Submodule.subset_span ⟨_, hu x, rfl⟩) (fun g => (hi g).integral_prod_right)

end Langlands.Global.GeneralLinearResidual
