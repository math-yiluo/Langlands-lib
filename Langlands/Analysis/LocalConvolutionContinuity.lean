import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Langlands.Representation.Archimedean.SmoothVectors

/-! # Continuity of convolutions with bounded compactly supported functions

On a locally compact group with a left Haar measure, let `φ` be bounded, measurable and compactly
supported, and `u` square integrable on every compact set. With `InnerRegularCompactLTTop`
for the measure, `x ↦ ∫ φ(x⁻¹ b) u(b) db` is continuous. Its value at `1` is bounded by
`‖φ‖₂ ‖1_K u‖₂` for every compact `K` containing the support of `φ`. -/

noncomputable section

open MeasureTheory
open scoped ENNReal Pointwise

set_option autoImplicit false

namespace Langlands.Analysis

variable {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A]
  [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [μ.IsHaarMeasure]

omit [IsTopologicalGroup A] [LocallyCompactSpace A] [BorelSpace A] in
theorem memLp_two_of_test (φ : A → ℂ) (hφm : Measurable φ) (hφb : ∃ C : ℝ, ∀ g, ‖φ g‖ ≤ C)
    (hφc : HasCompactSupport φ) : MemLp φ 2 μ := by
  obtain ⟨C, hC⟩ := hφb
  exact hφc.memLp_of_bound hφm.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

/-- Left translation `x ↦ φ(x⁻¹ ·)` is continuous into `L²`. -/
theorem continuous_leftTranslate_lp [μ.InnerRegularCompactLTTop] (φ : Lp ℂ 2 μ) :
    Continuous fun x : A => Lp.compMeasurePreserving (fun b => x⁻¹ * b)
      (measurePreserving_mul_left μ x⁻¹) φ := by
  let r : C(A × A, A) := ⟨fun p => p.1⁻¹ * p.2, (continuous_fst.inv).mul continuous_snd⟩
  have hgm : ∀ z : A, MeasurePreserving (r.curry z) μ μ := fun z =>
    measurePreserving_mul_left μ z⁻¹
  have h := (continuous_const (y := φ)).compMeasurePreservingLp r.curry.continuous hgm
    ENNReal.ofNat_ne_top
  exact h

omit [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A]
  [BorelSpace A] [μ.IsHaarMeasure] in
theorem integral_mul_eq_inner (v : A → ℂ) (hv : MemLp v 2 μ) (ψ : Lp ℂ 2 μ) :
    ∫ b, v b * ψ b ∂μ = inner ℂ ((hv.star).toLp _) ψ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hv.star] with b hb
  rw [hb, RCLike.inner_apply, Pi.star_apply, starRingEnd_apply, star_star, mul_comm]

/-- Continuity of `x ↦ ∫ φ(x⁻¹ b) u(b) db`. -/
theorem continuous_integral_leftTranslate_mul [μ.InnerRegularCompactLTTop] (φ : A → ℂ)
    (hφm : Measurable φ)
    (hφb : ∃ C : ℝ, ∀ g, ‖φ g‖ ≤ C) (hφc : HasCompactSupport φ) (u : A → ℂ)
    (hu : ∀ K : Set A, IsCompact K → MemLp (K.indicator u) 2 μ) :
    Continuous fun x => ∫ b, φ (x⁻¹ * b) * u b ∂μ := by
  have hφ2 := memLp_two_of_test μ φ hφm hφb hφc
  refine continuous_iff_continuousAt.mpr fun x₀ => ?_
  obtain ⟨U, hUc, hU⟩ := exists_compact_mem_nhds x₀
  set K' := U * tsupport φ with hK'
  have hK'c : IsCompact K' := hUc.mul hφc
  have hw := hu K' hK'c
  let T : A → ℂ := fun x => inner ℂ ((hw.star).toLp _)
    (Lp.compMeasurePreserving (fun b => x⁻¹ * b) (measurePreserving_mul_left μ x⁻¹)
      (hφ2.toLp φ))
  have hT : Continuous T :=
    continuous_const.inner (continuous_leftTranslate_lp μ (hφ2.toLp φ))
  refine (hT.continuousAt).congr ?_
  filter_upwards [hU] with x hx
  change inner ℂ _ _ = _
  rw [← integral_mul_eq_inner μ _ hw]
  symm
  calc ∫ b, φ (x⁻¹ * b) * u b ∂μ = ∫ b, K'.indicator u b * φ (x⁻¹ * b) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
        show φ (x⁻¹ * b) * u b = K'.indicator u b * φ (x⁻¹ * b)
        by_cases hb : φ (x⁻¹ * b) = 0
        · simp [hb]
        · have hmem : b ∈ K' := by
            refine ⟨x, hx, x⁻¹ * b, subset_tsupport φ hb, ?_⟩
            group
          rw [Set.indicator_of_mem hmem, mul_comm]
    _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_compMeasurePreserving (hφ2.toLp φ)
            (measurePreserving_mul_left μ x⁻¹),
          (measurePreserving_mul_left μ x⁻¹).quasiMeasurePreserving.ae_eq_comp
            (MemLp.coeFn_toLp hφ2)] with b h1 h2
        rw [h1]
        simp only [Function.comp_apply] at h2 ⊢
        rw [h2]

omit [IsTopologicalGroup A] [LocallyCompactSpace A] [BorelSpace A] in
/-- `|∫ φ u| ≤ ‖φ‖₂ ‖1_K u‖₂` for a compact `K` containing the support of `φ`. -/
theorem norm_integral_mul_le (φ : A → ℂ) (hφm : Measurable φ) (hφb : ∃ C : ℝ, ∀ g, ‖φ g‖ ≤ C)
    (hφc : HasCompactSupport φ) (u : A → ℂ) (K : Set A) (hK : tsupport φ ⊆ K)
    (hw : MemLp (K.indicator u) 2 μ) :
    ‖∫ b, φ b * u b ∂μ‖ ≤ (eLpNorm φ 2 μ).toReal * (eLpNorm (K.indicator u) 2 μ).toReal := by
  have hφ2 := memLp_two_of_test μ φ hφm hφb hφc
  have heq : ∫ b, φ b * u b ∂μ = ∫ b, K.indicator u b * φ b ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
    show φ b * u b = K.indicator u b * φ b
    by_cases hb : φ b = 0
    · simp [hb]
    · rw [Set.indicator_of_mem (hK (subset_tsupport φ hb)), mul_comm]
  rw [heq]
  have h2 : ∫ b, K.indicator u b * φ b ∂μ = ∫ b, K.indicator u b * (hφ2.toLp φ) b ∂μ :=
    integral_congr_ae (by
      filter_upwards [MemLp.coeFn_toLp hφ2] with b hb
      rw [hb])
  rw [h2, integral_mul_eq_inner μ _ hw]
  refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
  rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_star, mul_comm]

/-- Orbit integrals of test functions are Bochner integrable. -/
theorem integrable_smul_orbit_of_test {A : Type*} [Group A] [TopologicalSpace A]
    [MeasurableSpace A] [BorelSpace A] [T2Space A] [SecondCountableTopology A] (ν : Measure A)
    [IsFiniteMeasureOnCompacts ν]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (ρ : A →* (E →L[ℂ] E))
    (hρ : Langlands.Archimedean.IsContinuousRepresentation ρ) (φ : A → ℂ) (hφm : Measurable φ)
    (hφb : ∃ C : ℝ, ∀ g, ‖φ g‖ ≤ C) (hφc : HasCompactSupport φ) (u : E) :
    Integrable (fun g => φ g • ρ g u) ν := by
  obtain ⟨M, hM⟩ := hφb
  have hρu : Continuous fun g => ρ g u := by
    have h2 := hρ.comp (Continuous.prodMk_left (X := A) u)
    exact h2
  obtain ⟨B, hB⟩ := hφc.isCompact.exists_bound_of_continuousOn hρu.continuousOn
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp ?_
  · intro g hg
    by_contra hgt
    exact hg (by simp [image_eq_zero_of_notMem_tsupport hgt])
  · refine Measure.integrableOn_of_bounded (M := M * B) hφc.isCompact.measure_lt_top.ne
      (hφm.aestronglyMeasurable.smul hρu.aestronglyMeasurable) ?_
    rw [ae_restrict_iff' (isClosed_tsupport φ).measurableSet]
    refine Filter.Eventually.of_forall fun g hg => ?_
    rw [norm_smul]
    exact mul_le_mul (hM g) (hB g hg) (norm_nonneg _) ((norm_nonneg _).trans (hM g))

end Langlands.Analysis
