import Langlands.Global.LeftCosetImageMajorant

/-! # Integrability from compact sets of left-coset representatives -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Langlands.Global.LeftCosetSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- A nonnegative function has finite integral if each nonzero value is bounded by the
constant of some compact image containing its coset and the volume-weighted bounds
are summable. -/
theorem lintegral_lt_top_of_compact_image_bounds (Λ : Subgroup G) (hΛ : IsDiscrete (Λ : Set G))
    (μ : Measure G) [μ.IsMulLeftInvariant] {ι : Type*} [Countable ι]
    (B : ι → Set G) (hB : ∀ i, IsCompact (B i)) (M : ι → ℝ≥0∞)
    (hM : (∑' i, M i * μ (B i)) < ∞) {F : LeftCosetSpace Λ → ℝ≥0∞}
    (hcover : ∀ z, F z ≠ 0 → ∃ i, z ∈ mk Λ '' B i ∧ F z ≤ M i) :
    (∫⁻ z, F z ∂discreteQuotientMeasure Λ hΛ μ) < ∞ := by
  let : Countable Λ := countable_of_isDiscrete Λ hΛ
  let b (i : ι) := (mk Λ '' B i).indicator (fun _ => M i)
  have hS (i : ι) : MeasurableSet (mk Λ '' B i) := measurableSet_mk_image Λ (hB i)
  have hb (i : ι) : Measurable (b i) := measurable_const.indicator (hS i)
  have hle (z : LeftCosetSpace Λ) : F z ≤ ∑' i, b i z := by
    by_cases hz : F z = 0
    · simp [hz]
    obtain ⟨i, hi, hFi⟩ := hcover z hz
    exact (hFi.trans (by rw [show b i z = M i from indicator_of_mem hi _])).trans (ENNReal.le_tsum i)
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_tsum fun i => (hb i).aemeasurable]
  refine (ENNReal.tsum_le_tsum fun i => ?_).trans_lt hM
  simp only [b, lintegral_indicator_const (hS i)]
  exact mul_le_mul_right (quotientMeasure_mk_image_le Λ μ (isFundamentalDomain Λ hΛ μ) (hS i)) _

end Langlands.Global.LeftCosetSpace
