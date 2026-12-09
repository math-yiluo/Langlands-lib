import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Evaluation by a smooth compact test on a finite-dimensional function space -/

noncomputable section

open Set MeasureTheory TopologicalSpace
open scoped ContDiff Distributions Topology

set_option autoImplicit false

namespace Langlands.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {V : Submodule ℂ (E → ℂ)}
  (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
  (hV : ∀ f : V, ContinuousOn f.val Ω)

omit [FiniteDimensional ℝ E] in
include hV in
private theorem integrable_test_mul (ψ : 𝓓(Ω, ℂ)) (f : V) :
    Integrable (fun x => ψ x * f.val x) μ := by
  have hcont : Continuous fun x => ψ x * f.val x := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ tsupport ψ
    · exact ψ.continuous.continuousAt.mul
        ((hV f).continuousAt (Ω.isOpen.mem_nhds (ψ.tsupport_subset hx)))
    · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      change ψ y = 0 at hy
      simp [hy]
  exact hcont.integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_right

include hV in
private def testPairing : 𝓓(Ω, ℂ) →ₗ[ℂ] Module.Dual ℂ V where
  toFun ψ :=
    { toFun := fun f => ∫ x, ψ x * f.val x ∂μ
      map_add' f g := by
        change (∫ x, ψ x * (f.val x + g.val x) ∂μ) =
          (∫ x, ψ x * f.val x ∂μ) + (∫ x, ψ x * g.val x ∂μ)
        simp only [mul_add]
        exact integral_add (integrable_test_mul μ hV ψ f) (integrable_test_mul μ hV ψ g)
      map_smul' c f := by
        change (∫ x, ψ x * (c * f.val x) ∂μ) = c * (∫ x, ψ x * f.val x ∂μ)
        simp_rw [mul_left_comm (ψ _) c, integral_const_mul] }
  map_add' ψ ξ := by
    ext f
    change (∫ x, (ψ x + ξ x) * f.val x ∂μ) =
      (∫ x, ψ x * f.val x ∂μ) + (∫ x, ξ x * f.val x ∂μ)
    simp only [add_mul]
    exact integral_add (integrable_test_mul μ hV ψ f) (integrable_test_mul μ hV ξ f)
  map_smul' c ψ := by
    ext f
    change (∫ x, (c * ψ x) * f.val x ∂μ) = c * (∫ x, ψ x * f.val x ∂μ)
    simp only [mul_assoc, integral_const_mul]

/-- On a finite-dimensional space of functions continuous on an open set,
evaluation at any point in the set is integration against one smooth compact test. -/
def FiniteDimensionalTestEvaluationStatement : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (Ω : Opens E) (V : Submodule ℂ (E → ℂ)) [FiniteDimensional ℂ V],
    (∀ f : V, ContinuousOn f.val Ω) → ∀ x ∈ Ω,
      ∃ ψ : 𝓓(Ω, ℂ), ∀ f : V, f.val x = ∫ y, ψ y * f.val y ∂μ

theorem finiteDimensionalTestEvaluation : FiniteDimensionalTestEvaluationStatement := by
  intro E _ _ _ _ _ μ _ _ Ω V _ hV x hx
  let L : 𝓓(Ω, ℂ) →ₗ[ℂ] Module.Dual ℂ V := testPairing μ hV
  let eval : Module.Dual ℂ V := (LinearMap.proj x).comp V.subtype
  have hker : (⨅ ψ, LinearMap.ker (L ψ)) ≤ LinearMap.ker eval := by
    intro f hf
    change f.val x = 0
    have htests := (Submodule.mem_iInf _).mp hf
    have hae : ∀ᵐ y ∂μ, y ∈ Ω → f.val y = 0 := by
      apply Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        ((hV f).locallyIntegrableOn Ω.isOpen.measurableSet)
      intro β hβ hβc hβΩ
      let ψ : 𝓓(Ω, ℂ) := ⟨fun y => (β y : ℂ), Complex.ofRealCLM.contDiff.comp hβ,
        hβc.comp_left Complex.ofReal_zero,
        (tsupport_comp_subset Complex.ofReal_zero β).trans hβΩ⟩
      have hzero := LinearMap.mem_ker.mp (htests ψ)
      change (∫ y, (β y : ℂ) * f.val y ∂μ) = 0 at hzero
      simpa only [Complex.real_smul] using hzero
    have heq : EqOn f.val (fun _ => (0 : ℂ)) Ω := Measure.eqOn_open_of_ae_eq
      ((ae_restrict_iff' Ω.isOpen.measurableSet).mpr hae) Ω.isOpen (hV f) continuousOn_const
    exact heq hx
  have hmem := FiniteDimensional.mem_span_of_iInf_ker_le_ker hker
  rw [← LinearMap.coe_range, Submodule.span_eq] at hmem
  obtain ⟨ψ, hψ⟩ := hmem
  exact ⟨ψ, fun f => (LinearMap.congr_fun hψ f).symm⟩

end Langlands.Analysis
