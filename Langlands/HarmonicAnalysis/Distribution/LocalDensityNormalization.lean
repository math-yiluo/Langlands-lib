import Langlands.HarmonicAnalysis.Distribution.WeightedVectorField

/-! # Density normalization of infinitesimal distribution equations -/

noncomputable section

open Function Set Filter TopologicalSpace
open scoped ContDiff Distributions Topology

set_option autoImplicit false

namespace Langlands.HarmonicAnalysis

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] (Ω : Opens E)

/-- Infinitesimal preservation of the coordinate density `ρ` by a vector field.
This is the identity `div (ρ V) = 0` written by the product rule. -/
def HasZeroWeightedDivergence (ρ : E → ℝ) (V : E → E) : Prop :=
  ∀ x ∈ Ω, fderiv ℝ ρ x (V x) + ρ x * LinearMap.trace ℝ E (fderiv ℝ V x).toLinearMap = 0

variable {Ω} {ρ : E → ℝ} (hρ : ContDiffOn ℝ ∞ ρ Ω) (hpos : ∀ x ∈ Ω, 0 < ρ x)

omit [FiniteDimensional ℝ E] in
include hρ hpos in
private theorem contDiffOn_inv_density : ContDiffOn ℝ ∞ (fun x ↦ (ρ x)⁻¹) Ω :=
  hρ.inv fun x hx ↦ (hpos x hx).ne'

/-- Write an ordinary distribution in the normalization that removes the positive
coordinate density by dividing tests by `ρ`. -/
def localDensityNormalizedDistribution (T : 𝓓'(Ω, Y)) : 𝓓'(Ω, Y) :=
  T.comp (localScalarMultiplierCLM (contDiffOn_inv_density hρ hpos))

/-- Multiplication of the test by the density recovers the original evaluation. -/
theorem localDensityNormalizedDistribution_eval_mul (T : 𝓓'(Ω, Y)) (f : 𝓓(Ω, ℝ)) :
    localDensityNormalizedDistribution hρ hpos T (localScalarMultiplierCLM hρ f) = T f := by
  change T (localScalarMultiplierCLM (contDiffOn_inv_density hρ hpos)
    (localScalarMultiplierCLM hρ f)) = T f
  congr 1
  ext x
  by_cases hx : x ∈ Ω
  · simp only [localScalarMultiplierCLM_apply, mul_assoc]
    rw [mul_inv_cancel₀ (hpos x hx).ne', mul_one]
  · rw [TestFunction.zero_on_compl _ hx, f.zero_on_compl hx]

variable {ι : Type*} [Fintype ι] {V : ι → E → E} {β : ι → E → ℝ}
  (hV : ∀ j, ContDiffOn ℝ ∞ (V j) Ω) (hβ : ∀ j, ContDiffOn ℝ ∞ (β j) Ω)
  (hdiv : ∀ j, HasZeroWeightedDivergence Ω ρ (V j))
  (u : E) (hu : ∀ x ∈ Ω, u = ∑ j, β j x • V j x)

include hV hβ hdiv hu in
private theorem densityDerivative_constantDirection {x : E} (hx : x ∈ Ω) :
    fderiv ℝ ρ x u = ρ x * fieldWeightDerivative V β x := by
  have hdV (j : ι) : HasFDerivAt (V j) (fderiv ℝ (V j) x) x :=
    (((hV j).contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hfrozen : HasFDerivAt (fun y ↦ ∑ j, β j x • V j y)
      (∑ j, β j x • fderiv ℝ (V j) x) x :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (hdV j).const_smul _
  have htraceFrozen : LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ∑ j, β j x • V j y) x).toLinearMap =
      ∑ j, β j x * LinearMap.trace ℝ E (fderiv ℝ (V j) x).toLinearMap := by
    rw [hfrozen.fderiv, show (∑ j, β j x • fderiv ℝ (V j) x : E →L[ℝ] E).toLinearMap =
        ∑ j, β j x • (fderiv ℝ (V j) x).toLinearMap by ext z; simp, map_sum]
    simp
  have htrace := trace_fderiv_weightedVectorField hV hβ (W := fun _ ↦ u) hu hx
  have hconstant : fderiv ℝ (fun _ : E ↦ u) x = 0 := (hasFDerivAt_const u x).fderiv
  rw [hconstant, ContinuousLinearMap.toLinearMap_zero, map_zero, htraceFrozen] at htrace
  calc
    fderiv ℝ ρ x u = ∑ j, β j x * fderiv ℝ ρ x (V j x) := by
      rw [hu x hx, map_sum]
      simp
    _ = -(ρ x * ∑ j, β j x * LinearMap.trace ℝ E (fderiv ℝ (V j) x).toLinearMap) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h := hdiv j x hx
      have h' : fderiv ℝ ρ x (V j x) =
          -(ρ x * LinearMap.trace ℝ E (fderiv ℝ (V j) x).toLinearMap) := by linarith
      rw [h']
      ring
    _ = ρ x * fieldWeightDerivative V β x := by
      have h : (∑ j, β j x * LinearMap.trace ℝ E (fderiv ℝ (V j) x).toLinearMap) =
          -fieldWeightDerivative V β x := by linarith
      rw [h]
      ring

include hV hβ hdiv hu in
/-- If the distribution annihilates the given fields and they preserve `ρ`,
the normalized distribution annihilates each constant direction they generate
with smooth coefficients. -/
theorem eval_localDensityNormalizedDistribution_constantDerivative_eq_zero
    (T : 𝓓'(Ω, Y))
    (hT : ∀ j (f : 𝓓(Ω, ℝ)), T (smoothVectorFieldDerivativeTest (hV j) f) = 0)
    (f : 𝓓(Ω, ℝ)) :
    localDensityNormalizedDistribution hρ hpos T
      (smoothVectorFieldDerivativeTest (contDiffOn_const (c := u)) f) = 0 := by
  let g := localScalarMultiplierCLM (contDiffOn_inv_density hρ hpos) f
  let b := fieldWeightDerivative V β
  have hb : ContDiffOn ℝ ∞ b Ω := contDiffOn_fieldWeightDerivative hV hβ
  have hc : ContDiffOn ℝ ∞ (fun _ : E ↦ u) Ω := contDiffOn_const
  have heq : localScalarMultiplierCLM (contDiffOn_inv_density hρ hpos)
      (smoothVectorFieldDerivativeTest hc f) =
      smoothVectorFieldDerivativeTest hc g + localScalarMultiplierCLM hb g := by
    ext x
    by_cases hx : x ∈ Ω
    · have hfg : (f : E → ℝ) = fun z ↦ g z * ρ z := by
        funext z
        by_cases hz : z ∈ Ω
        · change f z = f z * (ρ z)⁻¹ * ρ z
          rw [mul_assoc, inv_mul_cancel₀ (hpos z hz).ne', mul_one]
        · simp [f.zero_on_compl hz, g.zero_on_compl hz]
      have hdg := (g.contDiff.differentiable (by simp) x).hasFDerivAt
      have hdρ := ((hρ.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      change fderiv ℝ (f : E → ℝ) x u * (ρ x)⁻¹ = fderiv ℝ (g : E → ℝ) x u + g x * b x
      rw [hfg]
      change fderiv ℝ ((g : E → ℝ) * ρ) x u * (ρ x)⁻¹ = _
      rw [(hdg.mul hdρ).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [densityDerivative_constantDirection hV hβ hdiv u hu hx]
      field_simp [(hpos x hx).ne']
      exact add_comm _ _
    · rw [TestFunction.zero_on_compl _ hx, TestFunction.zero_on_compl _ hx]
  change T (localScalarMultiplierCLM (contDiffOn_inv_density hρ hpos)
    (smoothVectorFieldDerivativeTest hc f)) = 0
  rw [heq]
  exact eval_smoothVectorFieldDerivativeTest_add_multiplier_eq_zero T hV hβ hT hc hu hb
    (fun _ _ ↦ rfl) g

end Langlands.HarmonicAnalysis
