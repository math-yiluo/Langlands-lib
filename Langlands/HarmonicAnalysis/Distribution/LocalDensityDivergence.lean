import Langlands.HarmonicAnalysis.Distribution.LocalDensityNormalization
import Langlands.HarmonicAnalysis.Distribution.VectorFieldDivergenceTest

noncomputable section

open Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions

namespace Langlands.HarmonicAnalysis

open Langlands.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E}

/-- The divergence of a field multiplied by a scalar density. -/
def densityWeightedDivergence (ρ : E → ℝ) (V : E → E) (x : E) : ℝ :=
  fderiv ℝ ρ x (V x) + ρ x * vectorFieldDivergence V x

theorem densityWeightedDivergence_weightedSum {ι : Type*} [Fintype ι]
    {ρ : E → ℝ} {V : ι → E → E} {β : ι → E → ℝ} {W : E → E}
    (hV : ∀ i, ContDiffOn ℝ ∞ (V i) Ω) (hβ : ∀ i, ContDiffOn ℝ ∞ (β i) Ω)
    (hW : ∀ x ∈ Ω, W x = ∑ i, β i x • V i x) {x : E} (hx : x ∈ Ω) :
    densityWeightedDivergence ρ W x =
      ∑ i, (ρ x * fderiv ℝ (β i) x (V i x) + β i x * densityWeightedDivergence ρ (V i) x) := by
  have hdiv : vectorFieldDivergence W x =
      (∑ i, β i x * vectorFieldDivergence (V i) x) + fieldWeightDerivative V β x := by
    unfold vectorFieldDivergence
    rw [trace_fderiv_weightedVectorField hV hβ hW hx]
    have hD (i : ι) : HasFDerivAt (fun y => β i x • V i y)
        (β i x • fderiv ℝ (V i) x) x :=
      (((hV i).contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt
        (by simp)).hasFDerivAt.const_smul (β i x)
    rw [(HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hD i).fderiv,
      ContinuousLinearMap.toLinearMap_sum, map_sum]
    simp only [ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]
  unfold densityWeightedDivergence
  rw [hdiv, hW x hx]
  simp only [map_sum, map_smul, smul_eq_mul, fieldWeightDerivative, mul_add,
    Finset.mul_sum, Finset.sum_add_distrib]
  have hsum : (∑ i, ρ x * (β i x * vectorFieldDivergence (V i) x)) =
      ∑ i, β i x * (ρ x * vectorFieldDivergence (V i) x) :=
    Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hsum]
  abel

theorem densityWeightedDivergence_weightedSum_of_zero {ι : Type*} [Fintype ι]
    {ρ : E → ℝ} {V : ι → E → E} {β : ι → E → ℝ} {W : E → E}
    (hV : ∀ i, ContDiffOn ℝ ∞ (V i) Ω) (hβ : ∀ i, ContDiffOn ℝ ∞ (β i) Ω)
    (hW : ∀ x ∈ Ω, W x = ∑ i, β i x • V i x)
    (hdiv : ∀ i, HasZeroWeightedDivergence Ω ρ (V i)) {x : E} (hx : x ∈ Ω) :
    densityWeightedDivergence ρ W x = ρ x * ∑ i, fderiv ℝ (β i) x (V i x) := by
  rw [densityWeightedDivergence_weightedSum hV hβ hW hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    have h : densityWeightedDivergence ρ (V i) x = 0 := hdiv i x hx
    rw [h, mul_zero, add_zero]

/-- On a density-preserving field, divergence transposition moves the
    directional derivative through multiplication by the density. -/
theorem vectorFieldDivergenceTest_mul_density_of_zero_weighted
    {ρ : E → ℝ} {V : E → E} (hρ : ContDiffOn ℝ ∞ ρ Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (hdiv : HasZeroWeightedDivergence Ω ρ V) (f : 𝓓(Ω, ℝ)) :
    vectorFieldDivergenceTest hV (localScalarMultiplierCLM hρ f) =
      localScalarMultiplierCLM hρ (-(smoothRealVectorFieldTestCLM hV f)) := by
  ext x
  by_cases hx : x ∈ Ω
  · have hρ' := ((hρ.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hf' := (f.contDiff.differentiable (by simp) x).hasFDerivAt
    have hmul : (localScalarMultiplierCLM hρ f : E → ℝ) = (f : E → ℝ) * ρ :=
      funext (localScalarMultiplierCLM_apply hρ f)
    have hdiv' : fderiv ℝ ρ x (V x) + ρ x * vectorFieldDivergence V x = 0 := hdiv x hx
    rw [vectorFieldDivergenceTest_apply, hmul, (hf'.mul hρ').fderiv, localScalarMultiplierCLM_apply]
    change -(f x * fderiv ℝ ρ x (V x) + ρ x * fderiv ℝ f x (V x) +
      f x * ρ x * vectorFieldDivergence V x) = -smoothRealVectorFieldTestCLM hV f x * ρ x
    rw [smoothRealVectorFieldTestCLM_apply]
    linear_combination -f x * hdiv'
  · exact ((vectorFieldDivergenceTest hV (localScalarMultiplierCLM hρ f)).zero_on_compl hx).trans
      ((localScalarMultiplierCLM hρ (-(smoothRealVectorFieldTestCLM hV f))).zero_on_compl hx).symm

/-- After dividing by a preserved density, infinitesimal invariance becomes
    annihilation of the divergence-transposed derivative. -/
theorem eval_localDensityNormalizedDistribution_vectorFieldDivergenceTest_eq_zero
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : 𝓓'(Ω, Y))
    {ρ : E → ℝ} {V : E → E} (hρ : ContDiffOn ℝ ∞ ρ Ω) (hpos : ∀ x ∈ Ω, 0 < ρ x)
    (hV : ContDiffOn ℝ ∞ V Ω) (hdiv : HasZeroWeightedDivergence Ω ρ V)
    (hD : ∀ f, D (smoothRealVectorFieldTestCLM hV f) = 0) (f : 𝓓(Ω, ℝ)) :
    localDensityNormalizedDistribution hρ hpos D (vectorFieldDivergenceTest hV f) = 0 := by
  have hρi : ContDiffOn ℝ ∞ (fun x => (ρ x)⁻¹) Ω := hρ.inv fun x hx => (hpos x hx).ne'
  let g := localScalarMultiplierCLM hρi f
  have hg : localScalarMultiplierCLM hρ g = f := by
    ext x
    by_cases hx : x ∈ Ω
    · rw [localScalarMultiplierCLM_apply, localScalarMultiplierCLM_apply, mul_assoc]
      exact (congrArg (f x * ·) (inv_mul_cancel₀ (hpos x hx).ne')).trans (mul_one _)
    · rw [(localScalarMultiplierCLM hρ g).zero_on_compl hx, f.zero_on_compl hx]
  have heq := (congrArg (vectorFieldDivergenceTest hV) hg.symm).trans
    (vectorFieldDivergenceTest_mul_density_of_zero_weighted hρ hV hdiv g)
  rw [heq, localDensityNormalizedDistribution_eval_mul hρ hpos, map_neg, hD, neg_zero]

end Langlands.HarmonicAnalysis
