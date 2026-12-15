import Langlands.Covering.KazhdanPatterson.KPRankTwoDiagonalInterchange

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
set_option autoImplicit false

namespace Langlands.KazhdanPatterson.RankTwoMoments
variable {Q J : Type*} [MeasurableSpace Q] {μ : Measure Q} {p q : J → Q → ℂ}

/-- Absolute integrability including the countable spectral sum. -/
def SeriesIntegrable (μ : Measure Q) (p : J → Q → ℂ) : Prop :=
  (∑' j, ∫⁻ z, ‖p j z‖ₑ ∂μ) < ⊤ ∧ ∀ j, Integrable (p j) μ

theorem SeriesIntegrable.restrict (h : SeriesIntegrable μ p) (s : Set Q) :
    SeriesIntegrable (μ.restrict s) p :=
  ⟨lt_of_le_of_lt (ENNReal.tsum_le_tsum fun _ => lintegral_mono' Measure.restrict_le_self
    (fun _ => le_rfl)) h.1, fun j => (h.2 j).restrict⟩

theorem SeriesIntegrable.congr (h : SeriesIntegrable μ p) (he : ∀ᵐ z ∂μ, ∀ j, p j z = q j z) :
    SeriesIntegrable μ q := by
  refine ⟨lt_of_eq_of_lt (tsum_congr fun j => lintegral_congr_ae ?_) h.1,
    fun j => (h.2 j).congr (he.mono fun _ hz => hz j)⟩
  filter_upwards [he] with z hz using congrArg (‖·‖ₑ) (hz j).symm

theorem SeriesIntegrable.add_measure {ν : Measure Q} (h : SeriesIntegrable μ p)
    (h' : SeriesIntegrable ν p) : SeriesIntegrable (μ + ν) p := by
  refine ⟨?_, fun j => (h.2 j).add_measure (h'.2 j)⟩
  simp only [lintegral_add_measure, ENNReal.tsum_add, ENNReal.add_lt_top, h.1, h'.1, and_self]

variable [Countable J]
theorem SeriesIntegrable.integrable (h : SeriesIntegrable μ p) :
    Integrable (fun z => ∑' j, p j z) μ := by
  refine ⟨(AEMeasurable.tsum fun j => (h.2 j).aemeasurable).aestronglyMeasurable,
    lt_of_le_of_lt (lintegral_mono fun _ => enorm_tsum_le_tsum_enorm) ?_⟩
  rw [lintegral_tsum fun j => (h.2 j).aemeasurable.enorm]
  exact h.1

variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
  {m : Measure Y} [SFinite m] {ν : Measure X} [SFinite ν]

theorem SeriesIntegrable.integral_eq {p : J → Y × X → ℂ} (h : SeriesIntegrable (m.prod ν) p) :
    (∫ z, ∑' j, p j z ∂m.prod ν) = cutoffSeries m ν p := by
  rw [integral_tsum (fun j => (h.2 j).1) h.1.ne]
  exact tsum_congr fun j => integral_prod_symm _ (h.2 j)

/-- An integrable fixed exterior suffices to compare the entire series, even if the
interior masses grow without bound. -/
theorem tendsto_cutoffSeries_sub {D : ℝ → Set Y} (hm : ∀ R, MeasurableSet (D R))
    (hex : ∀ y, ∀ᶠ R in atTop, y ∈ D R) {p w : J → Y × X → ℂ} {t : ℝ → J → Y × X → ℂ}
    (hp : ∀ R, SeriesIntegrable ((m.restrict (D R)).prod ν) p)
    (hw : SeriesIntegrable (m.prod ν) w)
    (he : ∀ᶠ R in atTop, ∀ j z, t R j z = if z.1 ∈ D R then p j z else w j z) :
    (∀ᶠ R in atTop, SeriesIntegrable (m.prod ν) (t R)) ∧
    Tendsto (fun R => cutoffSeries m ν (t R) - cutoffSeries (m.restrict (D R)) ν p) atTop (𝓝 0) := by
  let s (R : ℝ) := D R ×ˢ (univ : Set X)
  have hs (R) : MeasurableSet (s R) := (hm R).prod MeasurableSet.univ
  let g := fun z => ∑' j, w j z
  have hi : Integrable g (m.prod ν) := hw.integrable
  have hlim : Tendsto (fun R => ∫ z, (s R)ᶜ.indicator g z ∂m.prod ν) atTop (𝓝 0) := by
    rw [← integral_zero (μ := m.prod ν) (G := ℂ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖g z‖)
      (Eventually.of_forall fun R => hi.1.indicator (hs R).compl)
      (Eventually.of_forall fun _ => ae_of_all _ fun z => norm_indicator_le_norm_self g z) hi.norm ?_
    refine ae_of_all _ fun z => tendsto_const_nhds.congr' ?_
    filter_upwards [hex z.1] with R hR
    exact (indicator_of_notMem (not_not.mpr (show z ∈ s R from ⟨hR, trivial⟩)) g).symm
  suffices h : ∀ᶠ R in atTop, SeriesIntegrable (m.prod ν) (t R) ∧
      (∫ z, (s R)ᶜ.indicator g z ∂m.prod ν) =
        cutoffSeries m ν (t R) - cutoffSeries (m.restrict (D R)) ν p from
    ⟨h.mono fun _ h => h.1, hlim.congr' (h.mono fun _ h => h.2)⟩
  filter_upwards [he] with R hR
  have h₁ : ∀ᵐ z ∂(m.prod ν).restrict (s R), ∀ j, p j z = t R j z := by
    filter_upwards [ae_restrict_mem (hs R)] with z hz j
    rw [hR, ite_eq_left hz.1]
  have h₂ : ∀ᵐ z ∂(m.prod ν).restrict (s R)ᶜ, ∀ j, w j z = t R j z := by
    filter_upwards [ae_restrict_mem (hs R).compl] with z hz j
    rw [hR, ite_eq_right (fun h => hz ⟨h, trivial⟩)]
  have hpi := hp R
  rw [Measure.restrict_prod_eq_prod_univ] at hpi
  have ht := (hpi.congr h₁).add_measure ((hw.restrict _).congr h₂)
  rw [Measure.restrict_add_restrict_compl (hs R)] at ht
  refine ⟨ht, ?_⟩
  rw [integral_indicator (hs R).compl, ← ht.integral_eq, ← (hp R).integral_eq,
    Measure.restrict_prod_eq_prod_univ, eq_sub_iff_add_eq, add_comm]
  refine Eq.trans ?_ (integral_add_compl (hs R) ht.integrable)
  exact congrArg₂ (· + ·) (integral_congr_ae (h₁.mono fun _ hz => tsum_congr hz))
    (integral_congr_ae (h₂.mono fun _ hz => tsum_congr hz))

end Langlands.KazhdanPatterson.RankTwoMoments
