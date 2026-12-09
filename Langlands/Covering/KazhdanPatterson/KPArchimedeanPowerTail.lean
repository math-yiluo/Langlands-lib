import Langlands.Covering.KazhdanPatterson.KPComplexSimpleStages
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Concentration of archimedean inverse tail measures -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory Filter Set
open Langlands.LocalFactor.Archimedean (complexStandardMeasure)
open scoped ENNReal _root_.Topology

set_option autoImplicit false

universe u

/-- The measure on an archimedean tail with density `u ‖t‖ ^ (-d-d*u)`, pushed
through inversion. The dimension is one over the reals and two over the complex numbers. -/
def kpArchInverseTailMeasure {F : Type u} [NormedDivisionRing F] [MeasurableSpace F]
    (μ : Measure F) (A : Set F) (d u : ℝ) : Measure F :=
  if 0 < u then ENNReal.ofReal u •
    (((μ.restrict A).withDensity (fun t => ENNReal.ofReal (‖t‖ ^ (-d - d * u)))).map Inv.inv)
  else 0

/-- The real tails with positive and negative argument, respectively. -/
def kpRealPowerTail (positive : Bool) (c : ℝ) : Set ℝ :=
  if positive then Ioi c else Iio (-c)

/-- The complex tail outside the closed disc of radius `c`. -/
def kpComplexPowerTail (c : ℝ) : Set ℂ := {t | c < ‖t‖}

private theorem lintegral_Ioi_rpow_tail {c w : ℝ} (hc : 0 < c) (hw : 0 < w) :
    ∫⁻ t in Ioi c, ENNReal.ofReal (t ^ (-1 - w)) = ENNReal.ofReal (c ^ (-w) / w) := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi c)] fun t : ℝ => t ^ (-1 - w) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hc.trans ht).le _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by linarith) hc)
    hnonneg]
  rw [integral_Ioi_rpow_of_lt (by linarith) hc, show -1 - w + 1 = -w by ring,
    div_neg, neg_div, neg_neg]

private theorem lintegral_kpRealPowerTail {c u : ℝ} (hc : 0 < c) (hu : 0 < u)
    (positive : Bool) :
    ∫⁻ t in kpRealPowerTail positive c, ENNReal.ofReal (‖t‖ ^ (-1 - u)) =
      ENNReal.ofReal (c ^ (-u) / u) := by
  have hpos : (∫⁻ t in Ioi c, ENNReal.ofReal (‖t‖ ^ (-1 - u))) =
      ENNReal.ofReal (c ^ (-u) / u) := by
    rw [← lintegral_Ioi_rpow_tail hc hu]
    exact setLIntegral_congr_fun measurableSet_Ioi fun t ht => by
      rw [Real.norm_eq_abs, abs_of_pos (hc.trans ht)]
  cases positive
  · change (∫⁻ t in Iio (-c), ENNReal.ofReal (‖t‖ ^ (-1 - u))) = _
    have hreflect := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
      (s := Iio (-c)) (f := fun t => ENNReal.ofReal (‖t‖ ^ (-1 - u))) measurableSet_Iio
      (by fun_prop)
    have hset : Neg.neg ⁻¹' Iio (-c) = Ioi c := by ext t; simp
    rw [hset] at hreflect
    simp only [norm_neg] at hreflect
    exact hreflect.symm.trans hpos
  · exact hpos

private theorem lintegral_kpComplexPowerTail {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    ∫⁻ t in kpComplexPowerTail c, ENNReal.ofReal (‖t‖ ^ (-2 - 2 * u))
      ∂complexStandardMeasure.measure = ENNReal.ofReal ((2 * Real.pi) * c ^ (-2 * u) / u) := by
  let f : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖z‖ ^ (-2 - 2 * u))
  let g : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (p.1 ^ (-1 - 2 * u))
  let A := Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
  let B := Ioi c ×ˢ Ioo (-Real.pi) Real.pi
  have hA : MeasurableSet A := measurableSet_Ioi.prod measurableSet_Ioo
  have hB : MeasurableSet B := measurableSet_Ioi.prod measurableSet_Ioo
  have hsub : B ⊆ A := prod_mono (Ioi_subset_Ioi hc.le) Subset.rfl
  have hm : MeasurableSet (kpComplexPowerTail c) :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hpolar : (∫⁻ t in kpComplexPowerTail c, f t) = ∫⁻ p in B, g p := by
    rw [← lintegral_indicator hm, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
    change (∫⁻ p in A, _) = _
    rw [← Measure.restrict_restrict_of_subset (μ := volume) hsub, ← lintegral_indicator hB]
    apply setLIntegral_congr_fun hA
    intro p hp
    have hr : 0 < p.1 := hp.1
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
    have hmem : Complex.polarCoord.symm p ∈ kpComplexPowerTail c ↔ p ∈ B := by
      change c < ‖Complex.polarCoord.symm p‖ ↔ c < p.1 ∧ p.2 ∈ Ioo (-Real.pi) Real.pi
      rw [hnorm, and_iff_left hp.2]
    change ENNReal.ofReal p.1 • (kpComplexPowerTail c).indicator f (Complex.polarCoord.symm p) =
      B.indicator g p
    by_cases h : p ∈ B
    · rw [indicator_of_mem h, indicator_of_mem (hmem.mpr h)]
      dsimp only [f, g]
      rw [smul_eq_mul, hnorm, ← ENNReal.ofReal_mul hr.le]
      nth_rw 1 [← Real.rpow_one p.1]
      rw [← Real.rpow_add hr, show 1 + (-2 - 2 * u) = -1 - 2 * u by ring]
    · rw [indicator_of_notMem h, indicator_of_notMem (hmem.not.mpr h), smul_zero]
  change ∫⁻ t in kpComplexPowerTail c, f t ∂complexStandardMeasure.measure = _
  rw [SimpleStages.complexStandardMeasure_measure, LocalFactor.ComplexTate.measure,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, hpolar]
  have hg : Measurable g := by dsimp [g]; fun_prop
  change (2 : ℝ≥0∞) * (∫⁻ p in B, g p) = _
  rw [Measure.volume_eq_prod, setLIntegral_prod g hg.aemeasurable]
  change (2 : ℝ≥0∞) * (∫⁻ t in Ioi c,
    ∫⁻ _ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (t ^ (-1 - 2 * u))) = _
  simp_rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul Real.pi]
  have hfun : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (-1 - 2 * u)) := by fun_prop
  rw [lintegral_mul_const _ hfun, lintegral_Ioi_rpow_tail hc (by positivity : 0 < 2 * u)]
  rw [← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ c ^ (-(2 * u)) / (2 * u)),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  simp only [neg_mul]
  field_simp

/-- Evaluation on a measurable set as a density integral in the original coordinate. -/
theorem kpArchInverseTailMeasure_apply {F : Type u} [NormedDivisionRing F]
    [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) (A : Set F) (d : ℝ) {u : ℝ} (hu : 0 < u) {U : Set F}
    (hU : MeasurableSet U) :
    kpArchInverseTailMeasure μ A d u U = ENNReal.ofReal u *
      ∫⁻ t in Inv.inv ⁻¹' U ∩ A, ENNReal.ofReal (‖t‖ ^ (-d - d * u)) ∂μ := by
  rw [kpArchInverseTailMeasure, ite_eq_left hu, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply measurable_inv hU, withDensity_apply _ (measurable_inv hU),
    Measure.restrict_restrict (measurable_inv hU)]

/-- Exact mass of either real tail. -/
theorem kpRealInverseTailMeasure_univ (positive : Bool) {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    kpArchInverseTailMeasure volume (kpRealPowerTail positive c) 1 u univ =
      ENNReal.ofReal (c ^ (-u)) := by
  rw [kpArchInverseTailMeasure_apply volume _ _ hu MeasurableSet.univ, preimage_univ, univ_inter,
    one_mul, lintegral_kpRealPowerTail hc hu, ← ENNReal.ofReal_mul hu.le]
  congr 1
  field_simp

/-- Exact mass of the complex tail. -/
theorem kpComplexInverseTailMeasure_univ {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    kpArchInverseTailMeasure complexStandardMeasure.measure (kpComplexPowerTail c) 2 u univ =
      ENNReal.ofReal ((2 * Real.pi) * c ^ (-2 * u)) := by
  rw [kpArchInverseTailMeasure_apply _ _ _ hu MeasurableSet.univ, preimage_univ, univ_inter,
    lintegral_kpComplexPowerTail hc hu, ← ENNReal.ofReal_mul hu.le]
  congr 1
  field_simp

theorem isFiniteMeasure_kpRealInverseTailMeasure (positive : Bool) {c : ℝ} (hc : 0 < c) (u : ℝ) :
    IsFiniteMeasure (kpArchInverseTailMeasure volume (kpRealPowerTail positive c) 1 u) := by
  refine ⟨?_⟩
  by_cases hu : 0 < u
  · rw [kpRealInverseTailMeasure_univ positive hc hu]
    exact ENNReal.ofReal_lt_top
  · simp [kpArchInverseTailMeasure, hu]

theorem isFiniteMeasure_kpComplexInverseTailMeasure {c : ℝ} (hc : 0 < c) (u : ℝ) :
    IsFiniteMeasure (kpArchInverseTailMeasure complexStandardMeasure.measure (kpComplexPowerTail c)
      2 u) := by
  refine ⟨?_⟩
  by_cases hu : 0 < u
  · rw [kpComplexInverseTailMeasure_univ hc hu]
    exact ENNReal.ofReal_lt_top
  · simp [kpArchInverseTailMeasure, hu]

private theorem tendsto_kpArchInverseTailMeasure_of_univ {F : Type u} [NormedDivisionRing F]
    [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) (A : ℝ → Set F) (d m : ℝ) (hA : Antitone A)
    (hnorm : ∀ c, A c ⊆ {t | c < ‖t‖})
    (hfinite : ∀ {c : ℝ}, 0 < c → ∀ u, IsFiniteMeasure (kpArchInverseTailMeasure μ (A c) d u))
    (htotal : ∀ {c : ℝ}, 0 < c →
      Tendsto (fun u => (kpArchInverseTailMeasure μ (A c) d u).real univ)
        (𝓝[>] (0 : ℝ)) (𝓝 m))
    {c : ℝ} (hc : 0 < c) {U : Set F} (hU : IsOpen U) (h0 : (0 : F) ∈ U) :
    Tendsto (fun u => (kpArchInverseTailMeasure μ (A c) d u).real U)
      (𝓝[>] (0 : ℝ)) (𝓝 m) := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU (0 : F) h0
  let c' := max c r⁻¹
  have hcc' : c ≤ c' := le_max_left _ _
  have hsub : A c' ⊆ Inv.inv ⁻¹' U ∩ A c := by
    intro t ht
    have ht' : c' < ‖t‖ := hnorm c' ht
    refine ⟨hrU ?_, hA hcc' ht⟩
    rw [Metric.mem_ball, dist_zero_right, norm_inv]
    exact (inv_lt_comm₀ (hc.trans_le hcc' |>.trans ht') hr).2
      ((le_max_right c r⁻¹).trans_lt ht')
  refine (htotal (hc.trans_le hcc')).squeeze (htotal hc) ?_ ?_
  · intro u
    by_cases hu : 0 < u
    · let := hfinite hc u
      change (kpArchInverseTailMeasure μ (A c') d u univ).toReal ≤
        (kpArchInverseTailMeasure μ (A c) d u U).toReal
      apply ENNReal.toReal_mono (measure_lt_top _ _).ne
      rw [kpArchInverseTailMeasure_apply μ _ d hu MeasurableSet.univ,
        kpArchInverseTailMeasure_apply μ _ d hu hU.measurableSet, preimage_univ, univ_inter]
      gcongr
    · simp [kpArchInverseTailMeasure, hu]
  · intro u
    let := hfinite hc u
    exact measureReal_mono (subset_univ _)

private theorem tendsto_kpRealInverseTailMeasure_univ (positive : Bool) {c : ℝ}
    (hc : 0 < c) :
    Tendsto (fun u => (kpArchInverseTailMeasure volume (kpRealPowerTail positive c) 1 u).real univ)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hcont := (Real.continuous_const_rpow hc.ne').comp continuous_neg
  have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  simp only [Function.comp_apply, neg_zero, Real.rpow_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with u hu
  simp only [Function.comp_apply, measureReal_def, kpRealInverseTailMeasure_univ positive hc hu,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hc.le _)]

private theorem tendsto_kpComplexInverseTailMeasure_univ {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u => (kpArchInverseTailMeasure complexStandardMeasure.measure
      (kpComplexPowerTail c) 2 u).real univ) (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.pi)) := by
  have hcont : Continuous fun u : ℝ => (2 * Real.pi) * c ^ (-2 * u) :=
    continuous_const.mul ((Real.continuous_const_rpow hc.ne').comp
      (continuous_const.mul continuous_id))
  have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  simp only [mul_zero, Real.rpow_zero, mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with u hu
  have hnonneg : 0 ≤ (2 * Real.pi) * c ^ (-2 * u) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hc.le _)
  simp only [measureReal_def, kpComplexInverseTailMeasure_univ hc hu, ENNReal.toReal_ofReal hnonneg]

/-- The measures with parameter `u` on the two real tails and the complex tail
concentrate at zero with masses `1` on each real ray and `2 * π` over the complex plane. -/
def KPArchimedeanPowerTailConcentrationStatement : Prop :=
  (∀ (positive : Bool) {c : ℝ}, 0 < c → ∀ {U : Set ℝ}, IsOpen U → (0 : ℝ) ∈ U →
    Tendsto (fun u => (kpArchInverseTailMeasure volume (kpRealPowerTail positive c) 1 u).real U)
      (𝓝[>] (0 : ℝ)) (𝓝 1)) ∧
  (∀ {c : ℝ}, 0 < c → ∀ {U : Set ℂ}, IsOpen U → (0 : ℂ) ∈ U →
    Tendsto (fun u => (kpArchInverseTailMeasure complexStandardMeasure.measure
      (kpComplexPowerTail c) 2 u).real U) (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.pi)))

theorem kpArchimedeanPowerTailConcentration : KPArchimedeanPowerTailConcentrationStatement := by
  constructor
  · intro positive c hc U hU h0
    have hanti : Antitone (kpRealPowerTail positive) := by
      cases positive
      · exact fun a b hab => Iio_subset_Iio (neg_le_neg hab)
      · exact antitone_Ioi
    have hnorm (a : ℝ) : kpRealPowerTail positive a ⊆ {t | a < ‖t‖} := by
      intro t ht
      change a < ‖t‖
      rw [Real.norm_eq_abs]
      cases positive
      · change t < -a at ht
        exact lt_of_lt_of_le (by linarith) (neg_le_abs t)
      · exact lt_of_lt_of_le ht (le_abs_self _)
    exact tendsto_kpArchInverseTailMeasure_of_univ volume _ 1 1 hanti hnorm
      (isFiniteMeasure_kpRealInverseTailMeasure positive)
      (tendsto_kpRealInverseTailMeasure_univ positive) hc hU h0
  · intro c hc U hU h0
    have hanti : Antitone kpComplexPowerTail := fun _ _ hab _ ht => hab.trans_lt ht
    exact tendsto_kpArchInverseTailMeasure_of_univ complexStandardMeasure.measure
      kpComplexPowerTail 2 (2 * Real.pi) hanti (fun _ => Subset.rfl)
      (fun {c} hc u => isFiniteMeasure_kpComplexInverseTailMeasure (c := c) hc u)
      (fun {c} hc => tendsto_kpComplexInverseTailMeasure_univ (c := c) hc) hc hU h0

end Langlands.KazhdanPatterson
