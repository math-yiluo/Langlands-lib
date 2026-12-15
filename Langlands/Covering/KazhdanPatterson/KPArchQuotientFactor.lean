import Langlands.Analysis.Local.QuotientNormalizingFunction
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.QuotientInvariantComparison

/-! # Removing a left subgroup factor from a Haar integral -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.KPArchRadial
open QuotientIntegration _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {H : Subgroup G} [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
  {Y : Type*} [MeasurableSpace Y]

/-- Distribution of the remaining coordinates on the left quotient. The parametrization
need not be injective. -/
def quotientFactors (H : Subgroup G) [MeasurableSpace (LeftQuotient H)]
    (s : Y → G) (η : Measure Y) : Measure (LeftQuotient H) :=
  η.map (fun y => leftQuotientMap H (s y))

variable (hH : IsClosed (H : Set G)) (μ : Measure G) [μ.IsHaarMeasure]
  (τ : Measure H) [τ.IsHaarMeasure] [τ.IsMulRightInvariant]
  (s : Y → G) (hs : Measurable s) (η : Measure Y) (d : ℝ≥0∞)
  (hm : μ = d • (η.prod τ).map (fun z : Y × H => z.2.val * s z.1))

include hH hs hm in
theorem quotientFactors_compatible {ν : Measure (LeftQuotient H)} (hc : IsCompatible H μ τ ν) :
    ν = d • quotientFactors H s η := by
  have := hH.locallyCompactSpace
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  obtain ⟨ρ, -, hρ, -⟩ := exists_continuous_isNormalizingFunction H hH τ
  have hπ : Measurable (leftQuotientMap H) := continuous_quotient_mk'.measurable
  have hm' : Measurable (fun z : Y × H => z.2.val * s z.1) :=
    (continuous_subtype_val.measurable.comp measurable_snd).mul (hs.comp measurable_fst)
  have hq (k : H) (b : G) : leftQuotientMap H (k.val * b) = leftQuotientMap H b := by
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    simp [mul_inv_rev]
  have he (f : LeftQuotient H → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ q, f q ∂ν = ∫⁻ q, f q ∂(d • quotientFactors H s η) := by
    have hmF : Measurable (fun a => f (leftQuotientMap H a) * (ρ a : ℝ≥0∞)) :=
      (hf.comp hπ).mul hρ.measurable
    rw [hc.lintegral_eq_lintegral_mul_comp hH hρ hf, hm, lintegral_smul_measure,
      lintegral_map hmF hm', lintegral_smul_measure,
      quotientFactors, lintegral_map hf
        (show Measurable (fun y => leftQuotientMap H (s y)) from hπ.comp hs)]
    rw [lintegral_prod _ (by exact (hmF.comp hm').aemeasurable)]
    congr 1
    apply lintegral_congr
    intro y
    simp only [hq]
    have hmρ : Measurable (fun h : H => (ρ (h.val * s y) : ℝ≥0∞)) :=
      hρ.measurable.comp (continuous_subtype_val.mul_const _).measurable
    rw [lintegral_const_mul _ hmρ, hρ.lintegral_eq_one, mul_one]
  ext A hA
  simpa only [lintegral_indicator_one hA] using he (A.indicator 1) (measurable_one.indicator hA)

include hH hs hm in
theorem quotientFactors_invariant [μ.IsMulRightInvariant] [τ.Regular]
    (ν : Measure (LeftQuotient H)) [ν.Regular]
    (hi : ∀ g, MeasurePreserving (rightTranslate H g) ν ν) :
    ∃ b : ℝ≥0∞, ν = b • quotientFactors H s η := by
  by_cases hz : ν = 0
  · exact ⟨0, by simp [hz]⟩
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  obtain ⟨ν₀, h₀⟩ := compatibleMeasureExists H hH μ τ
  have := h₀.regular
  obtain ⟨b, -, hb⟩ := exists_pos_smul_eq_of_rightInvariant_quotient H hH τ ν ν₀ hz h₀.nonzero
    hi h₀.right_invariant
  exact ⟨ENNReal.ofReal b * d, by rw [hb, quotientFactors_compatible hH μ τ s hs η d hm h₀, mul_smul]⟩

end Langlands.KazhdanPatterson.KPArchRadial
