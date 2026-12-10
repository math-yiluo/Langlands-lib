import Langlands.Covering.KazhdanPatterson.KPArchimedeanUnitBallTail
import Langlands.Covering.KazhdanPatterson.KPRankOneResidueLimit
import Langlands.Covering.KazhdanPatterson.KPSelectedPlaceProduct
import Langlands.Covering.KazhdanPatterson.KPSimpleDivisorMassProduct

/-! # Power tails in archimedean completions -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Set
open NumberField (InfinitePlace)
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open Langlands.LocalFactor.Archimedean (complexStandardMeasure)
open scoped Classical ENNReal _root_.Topology

set_option autoImplicit false

universe u v

/-- The part of a power class outside the closed norm unit ball. -/
def kpNormPowerTail {F : Type u} [NormedField F] (n : ℕ) (ξ : Fˣ) : Set F :=
  {t | 1 < ‖t‖} ∩ powerClassSet n ξ

private theorem kpNormPowerTail_eq_of_surjective_pow {F : Type u} [NormedField F]
    {n : ℕ} (hn : n ≠ 0) (hpow : Function.Surjective (fun t : F => t ^ n)) (ξ : Fˣ) :
    kpNormPowerTail n ξ = {t : F | 1 < ‖t‖} := by
  refine inter_eq_left.mpr fun t ht => ?_
  have ht0 : t ≠ 0 := by
    rintro rfl
    change 1 < ‖(0 : F)‖ at ht
    rw [norm_zero] at ht
    exact (not_lt_of_ge zero_le_one) ht
  obtain ⟨b, hb⟩ := hpow (t / (ξ : F))
  have hb0 : b ≠ 0 := by
    rintro rfl
    change 0 ^ n = t / (ξ : F) at hb
    rw [zero_pow hn] at hb
    exact (div_ne_zero ht0 ξ.ne_zero) hb.symm
  refine ⟨Units.mk0 b hb0, ?_⟩
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, hb, mul_comm (ξ : F)]
    using div_mul_cancel₀ t ξ.ne_zero

private theorem kpNormPowerTail_real_of_odd {n : ℕ} (hn : n ≠ 0) (hodd : Odd n) (ξ : ℝˣ) :
    kpNormPowerTail n ξ = {t : ℝ | 1 < ‖t‖} := by
  refine kpNormPowerTail_eq_of_surjective_pow hn (fun t => ?_) ξ
  let b := |t| ^ ((n : ℝ)⁻¹)
  have hb : b ^ n = |t| := Real.rpow_inv_natCast_pow (abs_nonneg t) hn
  rcases le_total 0 t with ht | ht
  · exact ⟨b, hb.trans (abs_of_nonneg ht)⟩
  · refine ⟨-b, ?_⟩
    change (-b) ^ n = t
    rw [hodd.neg_pow, hb, abs_of_nonpos ht, neg_neg]

private theorem powerClassSet_real_of_even {n : ℕ} (hn : n ≠ 0) (heven : Even n) (ξ : ℝˣ) :
    powerClassSet n ξ = {t : ℝ | 0 < t / (ξ : ℝ)} := by
  ext t
  constructor
  · rintro ⟨b, rfl⟩
    simp only [mem_ofPred_eq, Units.val_mul, Units.val_pow_eq_pow_val]
    rw [mul_comm (ξ : ℝ), mul_div_cancel_right₀ _ ξ.ne_zero]
    exact heven.pow_pos b.ne_zero
  · intro ht
    let b := (t / (ξ : ℝ)) ^ ((n : ℝ)⁻¹)
    have hb : b ^ n = t / (ξ : ℝ) := Real.rpow_inv_natCast_pow (le_of_lt ht) hn
    have hb0 : b ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    refine ⟨Units.mk0 b hb0, ?_⟩
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, hb, mul_comm (ξ : ℝ)]
      using div_mul_cancel₀ t ξ.ne_zero

private theorem kpNormPowerTail_real_of_even {n : ℕ} (hn : n ≠ 0) (heven : Even n) (ξ : ℝˣ) :
    kpNormPowerTail n ξ = kpRealPowerTail (decide (0 < (ξ : ℝ))) 1 := by
  rw [kpNormPowerTail, powerClassSet_real_of_even hn heven]
  ext t
  rcases ξ.ne_zero.lt_or_gt with hξ | hξ
  · have hdiv : 0 < t / (ξ : ℝ) ↔ t < 0 := by
      rw [div_pos_iff]
      simp [hξ, hξ.not_gt]
    simp only [hξ.not_gt, decide_false, kpRealPowerTail, Bool.false_eq_true, ite_false,
      mem_Iio, mem_inter_iff, mem_ofPred_eq, hdiv, Real.norm_eq_abs]
    constructor
    · rintro ⟨ht, ht'⟩
      rw [abs_of_neg ht'] at ht
      linarith
    · intro ht
      have ht' : t < 0 := by linarith
      rw [abs_of_neg ht']
      exact ⟨by linarith, ht'⟩
  · simp only [hξ, decide_true, kpRealPowerTail, ite_true, mem_Ioi, mem_inter_iff, mem_ofPred_eq,
      div_pos_iff_of_pos_right hξ, Real.norm_eq_abs]
    constructor
    · rintro ⟨ht, ht'⟩
      simpa only [abs_of_pos ht'] using ht
    · intro ht
      have ht' : 0 < t := by linarith
      exact ⟨by simpa only [abs_of_pos ht'], ht'⟩

private theorem kpNormPowerTail_complex {n : ℕ} (hn : 0 < n) (ξ : ℂˣ) :
    kpNormPowerTail n ξ = kpComplexPowerTail 1 :=
  kpNormPowerTail_eq_of_surjective_pow hn.ne' (fun t => IsAlgClosed.exists_pow_nat_eq t hn) ξ

private theorem norm_ringEquiv_of_isometry {F : Type u} [NormedField F]
    {G : Type v} [NormedField G] (e : F ≃+* G) (he : Isometry e) (x : F) :
    ‖e x‖ = ‖x‖ := by
  simpa only [dist_eq_norm, map_zero, sub_zero] using he.dist_eq x 0

private theorem preimage_kpNormPowerTail {F : Type u} [NormedField F]
    {G : Type v} [NormedField G] (e : F ≃+* G) (he : Isometry e) (n : ℕ) (ξ : Gˣ) :
    e ⁻¹' kpNormPowerTail n ξ = kpNormPowerTail n (Units.map e.symm.toMonoidHom ξ) := by
  ext t
  simp only [mem_preimage, kpNormPowerTail, mem_inter_iff, mem_ofPred_eq,
    norm_ringEquiv_of_isometry e he]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨Units.map e.symm.toMonoidHom b, e.injective ?_⟩
    simp only [Units.val_mul, Units.val_pow_eq_pow_val] at hb
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map]
    change e (e.symm (ξ : G) * e.symm (b : G) ^ n) = e t
    simpa only [map_mul, map_pow, e.apply_symm_apply] using hb
  · rintro ⟨b, hb⟩
    refine ⟨Units.map e.toMonoidHom b, ?_⟩
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map] at hb ⊢
    change e.symm (ξ : G) * (b : F) ^ n = t at hb
    change (ξ : G) * e (b : F) ^ n = e t
    simpa only [map_mul, map_pow, e.apply_symm_apply] using congrArg e hb

private theorem kpArchEulerTailMeasure_map {F : Type u} [NormedField F] [MeasurableSpace F]
    [BorelSpace F] {G : Type v} [NormedField G] [MeasurableSpace G] [BorelSpace G]
    (e : F ≃+* G) (he : Isometry e) (μ : Measure F) {A : Set G} (hA : MeasurableSet A)
    (d : ℝ) (Γ : ℂ → ℂ) (n : ℕ) (t : ℝ) :
    kpArchEulerTailMeasure (μ.map e) A d Γ n t =
      (kpArchEulerTailMeasure μ (e ⁻¹' A) d Γ n t).map e := by
  by_cases ht : 0 < t
  · have hm := he.continuous.measurable
    ext U hU
    rw [Measure.map_apply hm hU, kpArchEulerTailMeasure_apply _ _ _ _ _ ht hU,
      kpArchEulerTailMeasure_apply _ _ _ _ _ ht (hm hU),
      setLIntegral_map ((measurable_inv hU).inter hA) (by fun_prop) hm]
    simp only [preimage_inter, ← preimage_comp, Function.comp_def, map_inv₀,
      norm_ringEquiv_of_isometry e he]
  · simp [kpArchEulerTailMeasure, kpArchInverseTailMeasure, ht]

private theorem isOpen_iff_preimage_of_ringIsometry {F : Type u} [NormedField F]
    {G : Type v} [NormedField G] (e : F ≃+* G) (he : Isometry e) (U : Set G) :
    IsOpen U ↔ IsOpen (e ⁻¹' U) := by
  let E : F ≃ᵢ G := ⟨e, he⟩
  exact E.toHomeomorph.isOpen_preimage.symm

private theorem transport_kpArchEulerTail {F : Type u} [NormedField F] [MeasurableSpace F]
    [BorelSpace F] {G : Type v} [NormedField G] [MeasurableSpace G] [BorelSpace G]
    (e : F ≃+* G) (he : Isometry e) (μ : Measure F) (A : Set G)
    (d : ℝ) (Γ : ℂ → ℂ) (n : ℕ) (m : ℝ)
    (h : IsOpen (e ⁻¹' A) ∧
      (∀ t, IsFiniteMeasure (kpArchEulerTailMeasure μ (e ⁻¹' A) d Γ n t)) ∧
      ∀ {U : Set F}, IsOpen U → 0 ∈ U →
        Tendsto (fun t => (kpArchEulerTailMeasure μ (e ⁻¹' A) d Γ n t).real U)
          (𝓝[>] (0 : ℝ)) (𝓝 m)) :
    IsOpen A ∧
      (∀ t, IsFiniteMeasure (kpArchEulerTailMeasure (μ.map e) A d Γ n t)) ∧
      ∀ {U : Set G}, IsOpen U → 0 ∈ U →
        Tendsto (fun t => (kpArchEulerTailMeasure (μ.map e) A d Γ n t).real U)
          (𝓝[>] (0 : ℝ)) (𝓝 m) := by
  obtain ⟨hA, hfinite, hlim⟩ := h
  have hA' := (isOpen_iff_preimage_of_ringIsometry e he A).mpr hA
  refine ⟨hA', ?_, ?_⟩
  · intro t
    let := hfinite t
    rw [kpArchEulerTailMeasure_map e he μ hA'.measurableSet]
    infer_instance
  · intro U hU h0
    simp_rw [kpArchEulerTailMeasure_map e he μ hA'.measurableSet,
      map_measureReal_apply he.continuous.measurable hU.measurableSet]
    exact hlim (hU.preimage he.continuous) (by simpa only [mem_preimage, map_zero] using h0)

variable {K : Type u} [Field K]

local instance (w : InfinitePlace K) : MeasurableSpace w.Completion := borel _
local instance (w : InfinitePlace K) : BorelSpace w.Completion := ⟨rfl⟩

/-- The Deligne Gamma factor at an infinite place. -/
def kpInfiniteGamma (w : InfinitePlace K) : ℂ → ℂ :=
  if w.IsReal then Complex.Gammaℝ else Complex.Gammaℂ

/-- Each archimedean power-class tail outside the norm unit ball is open.
Its Euler-scaled inverse measures are finite and concentrate at zero. -/
def KPArchimedeanCompletionTailStatement : Prop :=
  ∀ (w : InfinitePlace K) (n : ℕ), 0 < n → ∀ ξ : w.Completionˣ,
    let A := kpNormPowerTail n ξ
    let ν := kpArchEulerTailMeasure (kpSelectedInfiniteHaar w) A (w.mult : ℝ) (kpInfiniteGamma w) n
    IsOpen A ∧ (∀ t, IsFiniteMeasure (ν t)) ∧
      ∀ {U : Set w.Completion}, IsOpen U → 0 ∈ U →
        Tendsto (fun t => (ν t).real U) (𝓝[>] (0 : ℝ))
          (𝓝 (kpSimpleDivisorInfiniteClassMass n w))

theorem kpArchimedeanCompletionTail : KPArchimedeanCompletionTailStatement (K := K) := by
  intro w n hn ξ
  dsimp only
  by_cases hw : w.IsReal
  · let e := (ringEquivRealOfIsReal hw).symm
    have he : Isometry e := (isometryEquivRealOfIsReal hw).symm.isometry
    rw [kpSelectedInfiniteHaar, dite_eq_left hw, kpInfiniteGamma, ite_eq_left hw, hw.mult_eq_one,
      Nat.cast_one]
    change _ ∧ (∀ t, IsFiniteMeasure (kpArchEulerTailMeasure (volume.map e) _ _ _ _ t)) ∧ _
    apply transport_kpArchEulerTail e he volume
    rw [preimage_kpNormPowerTail e he]
    by_cases hn' : Even n
    · rw [kpNormPowerTail_real_of_even hn.ne' hn']
      refine ⟨?_, isFiniteMeasure_kpRealEulerTail _ n, ?_⟩
      · cases decide (0 < ((Units.map e.symm.toMonoidHom ξ : ℝˣ) : ℝ))
        · exact isOpen_Iio
        · exact isOpen_Ioi
      · intro U hU h0
        simpa only [kpSimpleDivisorInfiniteClassMass, hw, hn', and_self, ite_true, Nat.cast_ofNat]
          using (kpArchimedeanUnitBallTail.{0} n hn).1
            (decide (0 < ((Units.map e.symm.toMonoidHom ξ : ℝˣ) : ℝ))) hU h0
    · rw [kpNormPowerTail_real_of_odd hn.ne' (Nat.not_even_iff_odd.mp hn')]
      refine ⟨isOpen_lt continuous_const continuous_norm, ?_, ?_⟩
      · intro t
        rw [kpRealEulerFullTail_eq_add]
        let := isFiniteMeasure_kpRealEulerTail true n t
        let := isFiniteMeasure_kpRealEulerTail false n t
        infer_instance
      · intro U hU h0
        simpa only [kpSimpleDivisorInfiniteClassMass, hn', and_false, ite_false, Nat.cast_one,
          div_one] using tendsto_kpRealEulerFullTail n hn hU h0
  · have hw' := not_isReal_iff_isComplex.mp hw
    let e := (ringEquivComplexOfIsComplex hw').symm
    have he : Isometry e := (isometryEquivComplexOfIsComplex hw').symm.isometry
    rw [kpSelectedInfiniteHaar, dite_eq_right hw, kpInfiniteGamma, ite_eq_right hw,
      hw'.mult_eq_two, Nat.cast_ofNat]
    change _ ∧ (∀ t, IsFiniteMeasure (kpArchEulerTailMeasure
      (complexStandardMeasure.measure.map e) _ _ _ _ t)) ∧ _
    apply transport_kpArchEulerTail e he complexStandardMeasure.measure
    rw [preimage_kpNormPowerTail e he, kpNormPowerTail_complex hn]
    refine ⟨isOpen_lt continuous_const continuous_norm, isFiniteMeasure_kpComplexEulerTail n, ?_⟩
    intro U hU h0
    simpa only [kpSimpleDivisorInfiniteClassMass, hw, false_and, ite_false, Nat.cast_one, div_one]
      using (kpArchimedeanUnitBallTail.{0} n hn).2.1 hU h0

end Langlands.KazhdanPatterson
