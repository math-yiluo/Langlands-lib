import Langlands.Covering.KazhdanPatterson.KPArchimedeanEulerRatio
import Langlands.Covering.KazhdanPatterson.KPArchimedeanPowerTail

/-! # Euler-normalized archimedean tails at radius one -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Set
open Langlands.LocalFactor.Archimedean (complexStandardMeasure)
open scoped ENNReal Topology

set_option autoImplicit false

universe u

/-- The archimedean multiplier at the real parameter `n * u`. -/
def kpArchEulerRatio (Γ : ℂ → ℂ) (n : ℕ) (u : ℝ) : ℂ :=
  Γ ((n : ℂ) * (u : ℂ) + 1) / Γ ((n : ℂ) * (u : ℂ))

/-- The inverse tail measure with the Euler multiplier in place of `u`. -/
def kpArchEulerTailMeasure {F : Type*} [NormedDivisionRing F] [MeasurableSpace F]
    (μ : Measure F) (A : Set F) (d : ℝ) (Γ : ℂ → ℂ) (n : ℕ) (u : ℝ) : Measure F :=
  ENNReal.ofReal (kpArchEulerRatio Γ n u / (u : ℂ)).re • kpArchInverseTailMeasure μ A d u

theorem kpArchEulerTailMeasure_apply {F : Type*} [NormedDivisionRing F] [MeasurableSpace F]
    [BorelSpace F] (μ : Measure F) (A : Set F) (d : ℝ) (Γ : ℂ → ℂ) (n : ℕ)
    {u : ℝ} (hu : 0 < u) {U : Set F} (hU : MeasurableSet U) :
    kpArchEulerTailMeasure μ A d Γ n u U = ENNReal.ofReal (kpArchEulerRatio Γ n u).re *
      ∫⁻ t in Inv.inv ⁻¹' U ∩ A, ENNReal.ofReal (‖t‖ ^ (-d - d * u)) ∂μ := by
  rw [kpArchEulerTailMeasure, Measure.smul_apply, smul_eq_mul,
    kpArchInverseTailMeasure_apply μ A d hu hU, ← mul_assoc, mul_comm _ (ENNReal.ofReal u),
    ← ENNReal.ofReal_mul hu.le]
  congr 2
  have h := congrArg Complex.re
    (mul_div_cancel₀ (kpArchEulerRatio Γ n u) (Complex.ofReal_ne_zero.mpr hu.ne'))
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h

private theorem tendsto_realRatio_div (n : ℕ) (hn : 0 < n) :
    Tendsto (fun u : ℝ => (kpArchEulerRatio Complex.Gammaℝ n u / (u : ℂ)).re)
      (𝓝[>] (0 : ℝ)) (𝓝 ((n : ℝ) / 2)) := by
  simpa only [Function.comp_def, kpArchEulerRatio, Complex.div_ofNat_re, Complex.natCast_re] using
    (Complex.continuous_re.tendsto ((n : ℂ) / 2)).comp (kpArchimedeanEulerRatio n hn).1

private theorem tendsto_complexRatio_div (n : ℕ) (hn : 0 < n) :
    Tendsto (fun u : ℝ => (kpArchEulerRatio Complex.Gammaℂ n u / (u : ℂ)).re)
      (𝓝[>] (0 : ℝ)) (𝓝 ((n : ℝ) / (2 * Real.pi))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with u hu
  rw [kpArchEulerRatio, (kpArchimedeanEulerRatio n hn).2 hu]
  simpa only [Complex.ofReal_re, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_natCast] using congrArg Complex.re (Complex.ofReal_div (n : ℝ) (2 * Real.pi))

private theorem tendsto_mul_measureReal {F : Type*} [MeasurableSpace F]
    (a : ℝ → ℝ) (ν : ℝ → Measure F) (U : Set F) {m w : ℝ} (hm : 0 < m)
    (ha : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 m))
    (hν : Tendsto (fun u => (ν u).real U) (𝓝[>] (0 : ℝ)) (𝓝 w)) :
    Tendsto (fun u => (ENNReal.ofReal (a u) • ν u).real U) (𝓝[>] (0 : ℝ)) (𝓝 (m * w)) := by
  refine (ha.mul hν).congr' ?_
  filter_upwards [ha.eventually_const_lt hm] with u hu
  simp [ENNReal.toReal_ofReal hu.le]

private theorem tendsto_eulerRatio {Γ : ℂ → ℂ} {n : ℕ} {m : ℝ}
    (h : Tendsto (fun u : ℝ => (kpArchEulerRatio Γ n u / (u : ℂ)).re)
      (𝓝[>] (0 : ℝ)) (𝓝 m)) :
    Tendsto (fun u : ℝ => (kpArchEulerRatio Γ n u).re) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ht := (continuous_id.tendsto (0 : ℝ)).mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have ht' := ht.mul h
  simp only [id_eq, zero_mul] at ht'
  refine ht'.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with u hu
  have he := congrArg Complex.re
    (mul_div_cancel₀ (kpArchEulerRatio Γ n u) (Complex.ofReal_ne_zero.mpr hu.ne'))
  simpa only [id_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    using he

/-- At an archimedean unit-ball cutoff the Euler-scaled tail mass near zero
is `n / 2` on each real ray and `n` on the complex tail. The Euler-scaled
mass on a fixed compact piece tends to zero. -/
def KPArchimedeanUnitBallTailStatement : Prop :=
  ∀ (n : ℕ), 0 < n →
    (∀ (positive : Bool) {U : Set ℝ}, IsOpen U → (0 : ℝ) ∈ U →
      Tendsto (fun u => (kpArchEulerTailMeasure volume (kpRealPowerTail positive 1)
        1 Complex.Gammaℝ n u).real U) (𝓝[>] (0 : ℝ)) (𝓝 ((n : ℝ) / 2))) ∧
    (∀ {U : Set ℂ}, IsOpen U → (0 : ℂ) ∈ U →
      Tendsto (fun u => (kpArchEulerTailMeasure complexStandardMeasure.measure
        (kpComplexPowerTail 1) 2 Complex.Gammaℂ n u).real U)
          (𝓝[>] (0 : ℝ)) (𝓝 (n : ℝ))) ∧
    (∀ {F : Type u} [MeasurableSpace F] (μ : Measure F) (U : Set F),
      Tendsto (fun u => (ENNReal.ofReal (kpArchEulerRatio Complex.Gammaℝ n u).re • μ).real U)
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun u => (ENNReal.ofReal (kpArchEulerRatio Complex.Gammaℂ n u).re • μ).real U)
          (𝓝[>] (0 : ℝ)) (𝓝 0))

theorem kpArchimedeanUnitBallTail : KPArchimedeanUnitBallTailStatement := by
  intro n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hreal := tendsto_realRatio_div n hn
  have hcomplex := tendsto_complexRatio_div n hn
  refine ⟨?_, ?_, ?_⟩
  · intro positive U hU h0
    simpa only [kpArchEulerTailMeasure, mul_one] using tendsto_mul_measureReal _
      (fun u => kpArchInverseTailMeasure volume (kpRealPowerTail positive 1) 1 u) U
      (div_pos hn' two_pos) hreal
      (kpArchimedeanPowerTailConcentration.1 positive one_pos hU h0)
  · intro U hU h0
    have hpi : 0 < 2 * Real.pi := by positivity
    simpa only [kpArchEulerTailMeasure, div_mul_cancel₀ _ hpi.ne'] using
      tendsto_mul_measureReal _ (fun u => kpArchInverseTailMeasure complexStandardMeasure.measure
        (kpComplexPowerTail 1) 2 u) U (div_pos hn' hpi) hcomplex
        (kpArchimedeanPowerTailConcentration.2 one_pos hU h0)
  · intro F _ μ U
    have hzero (Γ : ℂ → ℂ) (h : Tendsto (fun u : ℝ => (kpArchEulerRatio Γ n u).re)
        (𝓝[>] (0 : ℝ)) (𝓝 0)) :
        Tendsto (fun u => (ENNReal.ofReal (kpArchEulerRatio Γ n u).re • μ).real U)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h' : Tendsto (fun u => max (kpArchEulerRatio Γ n u).re 0)
          (𝓝[>] (0 : ℝ)) (𝓝 (max 0 0)) := h.max tendsto_const_nhds
      simpa only [max_self, zero_mul, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal']
        using h'.mul tendsto_const_nhds (b := μ.real U)
    exact ⟨hzero _ (tendsto_eulerRatio hreal), hzero _ (tendsto_eulerRatio hcomplex)⟩

/-- The two real rays exhaust the complement of the norm unit ball. -/
theorem kpRealPowerTail_union :
    kpRealPowerTail true 1 ∪ kpRealPowerTail false 1 = {t : ℝ | 1 < ‖t‖} := by
  ext t
  simp only [kpRealPowerTail, ite_true, Bool.false_eq_true, ite_false, mem_union,
    mem_Ioi, mem_Iio, mem_ofPred_eq, Real.norm_eq_abs]
  obtain h | h := le_total 0 t
  · rw [abs_of_nonneg h]
    constructor <;> intro ht
    · obtain ht | ht := ht
      · exact ht
      · linarith
    · exact Or.inl ht
  · rw [abs_of_nonpos h]
    constructor <;> intro ht
    · obtain ht | ht := ht <;> linarith
    · right
      linarith

theorem isFiniteMeasure_kpRealEulerTail (positive : Bool) (n : ℕ) (u : ℝ) :
    IsFiniteMeasure (kpArchEulerTailMeasure volume (kpRealPowerTail positive 1)
      1 Complex.Gammaℝ n u) := by
  let := isFiniteMeasure_kpRealInverseTailMeasure positive one_pos u
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem isFiniteMeasure_kpComplexEulerTail (n : ℕ) (u : ℝ) :
    IsFiniteMeasure (kpArchEulerTailMeasure complexStandardMeasure.measure (kpComplexPowerTail 1)
      2 Complex.Gammaℂ n u) := by
  let := isFiniteMeasure_kpComplexInverseTailMeasure one_pos u
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem kpRealEulerFullTail_eq_add (n : ℕ) (u : ℝ) :
    kpArchEulerTailMeasure volume {t : ℝ | 1 < ‖t‖} 1 Complex.Gammaℝ n u =
      kpArchEulerTailMeasure volume (kpRealPowerTail true 1) 1 Complex.Gammaℝ n u +
      kpArchEulerTailMeasure volume (kpRealPowerTail false 1) 1 Complex.Gammaℝ n u := by
  have hd : Disjoint (kpRealPowerTail true 1) (kpRealPowerTail false 1) := by
    rw [Set.disjoint_left]
    intro t ht₁ ht₂
    change 1 < t at ht₁
    change t < -1 at ht₂
    linarith
  have hm : MeasurableSet (kpRealPowerTail false 1) := measurableSet_Iio
  by_cases hu : 0 < u
  · simp only [← kpRealPowerTail_union, kpArchEulerTailMeasure, kpArchInverseTailMeasure,
      ite_eq_left hu, Measure.restrict_union hd hm, withDensity_add_measure,
      Measure.map_add _ _ measurable_inv, smul_add]
  · simp [kpArchEulerTailMeasure, kpArchInverseTailMeasure, hu]

/-- When both rays belong to the same power class, their normalized masses add. -/
theorem tendsto_kpRealEulerFullTail (n : ℕ) (hn : 0 < n) {U : Set ℝ}
    (hU : IsOpen U) (h0 : (0 : ℝ) ∈ U) :
    Tendsto (fun u => (kpArchEulerTailMeasure volume {t : ℝ | 1 < ‖t‖}
      1 Complex.Gammaℝ n u).real U) (𝓝[>] (0 : ℝ)) (𝓝 (n : ℝ)) := by
  have h := ((kpArchimedeanUnitBallTail.{0} n hn).1 true hU h0).add
    ((kpArchimedeanUnitBallTail.{0} n hn).1 false hU h0)
  rw [show (n : ℝ) / 2 + (n : ℝ) / 2 = n by ring] at h
  refine h.congr fun u => ?_
  let := isFiniteMeasure_kpRealEulerTail true n u
  let := isFiniteMeasure_kpRealEulerTail false n u
  rw [kpRealEulerFullTail_eq_add, measureReal_add_apply]

end Langlands.KazhdanPatterson
