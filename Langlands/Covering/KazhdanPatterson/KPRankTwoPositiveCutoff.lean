import Langlands.Covering.KazhdanPatterson.KPRankTwoSeriesTail
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace Langlands.KazhdanPatterson.RankTwoMoments

variable {Y X J Ω : Type*} [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y]
  [LocallyCompactSpace Y] [T2Space Y] [FirstCountableTopology Y]
  {μ : Measure Y} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
  [MeasurableSpace Ω] {m : Measure Ω}

/-- Fatou's inequality upgrades compact integral comparisons to pointwise bounds. -/
theorem integral_le_of_compact_comparison {u : Y → Ω → ℝ≥0∞} {b : Y → ℝ≥0∞}
    (hu : ∀ y, Measurable (u y)) (h : ∀ o, Continuous (fun y => u y o)) (hb : Continuous b)
    (he : ∀ D : Set Y, IsCompact D → (∫⁻ y in D, ∫⁻ o, u y o ∂m ∂μ) ≤ ∫⁻ y in D, b y ∂μ)
    (y : Y) : (∫⁻ o, u y o ∂m) ≤ b y := by
  by_contra! hn
  obtain ⟨a, ha, ha'⟩ := exists_between hn
  obtain ⟨c, hc, hc'⟩ := exists_between ha'
  have hl : c < liminf (fun z => ∫⁻ o, u z o ∂m) (𝓝 y) := by
    refine lt_of_lt_of_le hc' (le_trans ?_ (lintegral_liminf_le hu))
    exact lintegral_mono fun o => le_of_eq ((h o).tendsto y).liminf_eq.symm
  obtain ⟨D, hd, hs, hD⟩ := local_compact_nhds (((hb.tendsto y).eventually (gt_mem_nhds ha)).and
    (eventually_lt_of_lt_liminf hl))
  have h₁ : (∫⁻ _ in D, c ∂μ) ≤ ∫⁻ y in D, ∫⁻ o, u y o ∂m ∂μ :=
    setLIntegral_mono' hD.measurableSet fun _ hz => (hs hz).2.le
  have h₂ : (∫⁻ y in D, b y ∂μ) ≤ ∫⁻ _ in D, a ∂μ :=
    setLIntegral_mono' hD.measurableSet fun _ hz => (hs hz).1.le
  have h₃ := h₁.trans ((he D hD).trans h₂)
  rw [setLIntegral_const, setLIntegral_const] at h₃
  exact (not_le_of_gt (ENNReal.mul_lt_mul_left (Measure.measure_pos_of_mem_nhds μ hd).ne'
    hD.measure_lt_top.ne hc)) h₃

variable [MeasurableSpace X] [Countable J] {σ : Measure X} [SFinite σ]
  {p : J → Y × X → ℂ} {d : Y → ℂ}

/-- Positive spectral expansion of a continuous density on every compact cutoff. -/
def PositiveCutoffIdentity (μ : Measure Y) (σ : Measure X) (p : J → Y × X → ℂ) (d : Y → ℂ) : Prop :=
  Continuous d ∧ (∀ y, 0 ≤ (d y).re) ∧ (∀ j, Measurable (p j)) ∧
  (∀ j x, Continuous (fun y => p j (y,x))) ∧ (∀ j z, (p j z).re = ‖p j z‖) ∧
  ∀ D : Set Y, IsCompact D → SeriesIntegrable ((μ.restrict D).prod σ) p ∧
    (∫ y in D, d y ∂μ) = cutoffSeries (μ.restrict D) σ p

variable [MeasurableSpace J] [MeasurableSingletonClass J]
theorem PositiveCutoffIdentity.pointwise (h : PositiveCutoffIdentity μ σ p d) (y : Y) :
    (∫⁻ o : J × X, ‖p o.1 (y,o.2)‖ₑ ∂Measure.count.prod σ) ≤ ENNReal.ofReal (d y).re := by
  obtain ⟨hd, hn, hm, hc, hp, he⟩ := h
  have hu (z : Y) : Measurable (fun o : J × X => ‖p o.1 (z,o.2)‖ₑ) := by
    apply measurable_from_prod_countable_right
    exact fun j => ((hm j).comp measurable_prodMk_left).enorm
  refine integral_le_of_compact_comparison (μ := μ) hu (fun o => (hc o.1 o.2).enorm)
    (ENNReal.continuous_ofReal.comp (Complex.continuous_re.comp hd)) (fun D hD => ?_) y
  let : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hD.measure_lt_top (μ := μ)⟩
  obtain ⟨hi, hsum⟩ := he D hD
  have hid : Integrable d (μ.restrict D) := hd.continuousOn.integrableOn_compact hD
  have hs : Summable (fun j => ∫ z, ‖p j z‖ ∂(μ.restrict D).prod σ) := by
    simp_rw [fun j => integral_norm_eq_lintegral_enorm (hi.2 j).1]
    exact ENNReal.summable_toReal hi.1.ne
  have ht : Summable (fun j => ∫ z, p j z ∂(μ.restrict D).prod σ) :=
    hs.of_norm_bounded fun j => norm_integral_le_integral_norm _
  have hreal : ∫ y in D, (d y).re ∂μ = ∑' j, ∫ z, ‖p j z‖ ∂(μ.restrict D).prod σ := by
    have ha : (∫ y in D, (d y).re ∂μ) = (∫ y in D, d y ∂μ).re :=
      Complex.reCLM.integral_comp_comm hid
    rw [ha, hsum, ← hi.integral_eq, integral_tsum (fun j => (hi.2 j).1) hi.1.ne, Complex.re_tsum ht]
    refine tsum_congr fun j => ?_
    exact (Complex.reCLM.integral_comp_comm (hi.2 j)).symm.trans
      (integral_congr_ae (ae_of_all _ (hp j)))
  simp only [Function.comp_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun y => (d y).re) hid.re (ae_of_all _ hn), hreal,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hs]
  simp_rw [fun z => lintegral_prod _ (hu z).aemeasurable (μ := Measure.count) (ν := σ),
    lintegral_count, fun j => ofReal_integral_norm_eq_lintegral_enorm (hi.2 j)]
  rw [lintegral_tsum (fun j => ((hm j).enorm.lintegral_prod_right').aemeasurable)]
  exact le_of_eq (tsum_congr fun j => (lintegral_prod _ (hm j).enorm.aemeasurable).symm)

end Langlands.KazhdanPatterson.RankTwoMoments
