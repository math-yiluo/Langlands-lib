import Langlands.Covering.KazhdanPatterson.KPFiniteUnitBallEulerTail
import Langlands.Global.Factors.HeckeCompletedLFunctionNormPower

/-! # Local measures for the selected-place Euler integral -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter IsDedekindDomain MeasureTheory NumberField Set
open Langlands.Global hiding InfinitePlace FinitePlace
open Langlands.Global.CompletionPadic
open Langlands.Global.RankinSelbergGlobal.RectangleTate
open Langlands.LocalFactor.Archimedean (complexStandardMeasure)
open Langlands.LocalFactor.PadicAbelian (spectralVariable)
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Classical ENNReal NNReal _root_.Topology

attribute [local instance] completionMeasurableSpace completionBorelSpace completionSecondCountable

universe u

variable {K : Type u} [Field K] [NumberField K] (S : Finset (Langlands.Global.FinitePlace K))

/-- The ratio of the selected local Euler factors at `z + 1` and `z`. -/
def kpSelectedEulerRatio (j : KPSelectedProductIndex S) (z : ℂ) : ℂ :=
  match j with
  | .inl w => kpInfiniteGamma w (z + 1) / kpInfiniteGamma w z
  | .inr v => kpFiniteEulerRatio v.1 z

/-- The exponent converting the completion norm to the idelic absolute value. -/
def kpSelectedNormDegree : KPSelectedProductIndex S → ℝ
  | .inl w => w.mult
  | .inr _ => 1

/-- The inverse-tail mass belonging to an individual local power class. -/
def kpSelectedPowerClassMass (n : ℕ) : KPSelectedProductIndex S → ℝ
  | .inl w => kpSimpleDivisorInfiniteClassMass n w
  | .inr v => HeightOneSpectrum.adicAbv K v.1 (n : K) / (n : ℝ)

omit [NumberField K] in
private theorem kpInfiniteGamma_ofReal {w : InfinitePlace K} {x : ℝ} (hx : 0 < x) :
    ∃ a : ℝ, 0 < a ∧ kpInfiniteGamma w (x : ℂ) = a := by
  by_cases hw : w.IsReal
  · simpa only [kpInfiniteGamma, ite_eq_left hw] using Gammaℝ_ofReal_eq hx
  · simpa only [kpInfiniteGamma, ite_eq_right hw] using Gammaℂ_ofReal_eq hx

theorem kpSelectedEulerRatio_ofReal (j : KPSelectedProductIndex S) {x : ℝ} (hx : 0 < x) :
    let R := kpSelectedEulerRatio S j (x : ℂ)
    0 < R.re ∧ R = (R.re : ℂ) := by
  rcases j with w | v
  · obtain ⟨a, ha, hGa⟩ := kpInfiniteGamma_ofReal (w := w) hx
    obtain ⟨b, hb, hGb⟩ := kpInfiniteGamma_ofReal (w := w) (show 0 < x + 1 by linarith)
    change 0 < (kpInfiniteGamma w ((x : ℂ) + 1) / kpInfiniteGamma w (x : ℂ)).re ∧ _
    simp only [kpSelectedEulerRatio, ← Complex.ofReal_one, ← Complex.ofReal_add, hGa, hGb,
      ← Complex.ofReal_div, Complex.ofReal_re, and_true]
    exact div_pos hb ha
  · simp only [kpSelectedEulerRatio, kpFiniteEulerRatio_ofReal, Complex.ofReal_re, and_true]
    exact kpFiniteEulerRealRatio_pos v.1 hx

omit [NumberField K] in
private theorem kpInfiniteGamma_ne_zero {w : InfinitePlace K} {z : ℂ}
    (hz : 0 < z.re) : kpInfiniteGamma w z ≠ 0 := by
  by_cases hw : w.IsReal
  · simpa only [kpInfiniteGamma, ite_eq_left hw] using Complex.Gammaℝ_ne_zero_of_re_pos hz
  · rw [kpInfiniteGamma, ite_eq_right hw, Complex.Gammaℂ_def]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr
      (Or.inl (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))))
      (Complex.Gamma_ne_zero_of_re_pos hz)

omit [NumberField K] in
private theorem kpInfiniteGamma_differentiableAt {w : InfinitePlace K} {z : ℂ}
    (hz : 0 < z.re) : DifferentiableAt ℂ (kpInfiniteGamma w) z := by
  have hΓ := kpInfiniteGamma_ne_zero (w := w) hz
  by_cases hw : w.IsReal
  · rw [kpInfiniteGamma, ite_eq_left hw] at hΓ ⊢
    simpa only [Pi.inv_def, inv_inv] using Complex.differentiable_Gammaℝ_inv.differentiableAt.inv
      (inv_ne_zero hΓ)
  · rw [kpInfiniteGamma, ite_eq_right hw] at hΓ ⊢
    simpa only [Pi.inv_def, inv_inv] using Complex.differentiable_Gammaℂ_inv.differentiableAt.inv
      (inv_ne_zero hΓ)

theorem differentiableOn_kpSelectedEulerRatio (j : KPSelectedProductIndex S) :
    DifferentiableOn ℂ (kpSelectedEulerRatio S j) {z : ℂ | 0 < z.re} := by
  intro z hz
  change 0 < z.re at hz
  have hz' : 0 < (z + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  rcases j with w | v
  · exact DifferentiableAt.differentiableWithinAt
      ((kpInfiniteGamma_differentiableAt hz').comp z (differentiableAt_id.add_const 1) |>.div
        (kpInfiniteGamma_differentiableAt hz) (kpInfiniteGamma_ne_zero hz))
  · have hs : Differentiable ℂ (spectralVariable (topologicalData v.1)) := by
      unfold spectralVariable
      fun_prop
    have hq : (1 : ℝ) < Ideal.absNorm v.1.asIdeal := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.1
    have hd : 1 - spectralVariable (topologicalData v.1) (z + 1) ≠ 0 := by
      have h := Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos hz')
      rw [← HeckeEulerProduct.norm_spectralVariable] at h
      intro he
      rw [← sub_eq_zero.mp he, norm_one] at h
      exact (lt_irrefl 1) h
    exact DifferentiableAt.differentiableWithinAt
      ((hs.differentiableAt.const_sub 1).div
        ((hs.differentiableAt.comp z (differentiableAt_id.add_const 1)).const_sub 1) hd)

section Cut

variable {F : Type u} [NormedField F]

/-- A coordinate either stays in the closed unit ball or runs through a power-class tail. -/
def kpSelectedCutRegion (n : ℕ) : Option Fˣ → Set F
  | none => Metric.closedBall 0 1
  | some ξ => kpNormPowerTail n ξ

/-- The compact coordinate is unchanged, and a tail coordinate is inverted. -/
def kpSelectedCutCoordinate : Option Fˣ → F → F
  | none => id
  | some _ => Inv.inv

/-- The modulus of the tail coroot weight, with density one on the compact piece. -/
def kpSelectedCutDensity (d t : ℝ) : Option Fˣ → F → ℝ≥0
  | none => fun _ => 1
  | some _ => fun x => (‖x‖ ^ (-d - d * t)).toNNReal

variable [MeasurableSpace F] [BorelSpace F]

theorem measurable_kpSelectedCutCoordinate (a : Option Fˣ) :
    Measurable (kpSelectedCutCoordinate a) := by
  cases a with
  | none => exact measurable_id
  | some ξ => exact measurable_inv

theorem measurable_kpSelectedCutDensity (d t : ℝ) (a : Option Fˣ) :
    Measurable (kpSelectedCutDensity d t a) := by
  cases a with
  | none => exact measurable_const
  | some ξ =>
    change Measurable (fun x : F => (‖x‖ ^ (-d - d * t)).toNNReal)
    exact measurable_real_toNNReal.comp (by fun_prop)

/-- The coordinate measure before inversion and Euler normalization. -/
def kpSelectedCutMeasure (μ : Measure F) (n : ℕ) (d t : ℝ) (a : Option Fˣ) : Measure F :=
  (μ.restrict (kpSelectedCutRegion n a)).withDensity (fun x => kpSelectedCutDensity d t a x)

omit [BorelSpace F] in
/-- On the compact piece, the cut measure is the restriction to the unit ball. -/
theorem kpSelectedCutMeasure_none (μ : Measure F) (n : ℕ) (d t : ℝ) :
    kpSelectedCutMeasure μ n d t none = μ.restrict (Metric.closedBall 0 1) := by
  rw [kpSelectedCutMeasure, kpSelectedCutRegion]
  simp only [kpSelectedCutDensity, ENNReal.coe_one, withDensity_const, one_smul]

omit [MeasurableSpace F] [BorelSpace F] in
/-- Both kinds of coordinate map into the closed unit ball on the region of integration. -/
theorem kpSelectedCutCoordinate_mem_closedBall {n : ℕ} {a : Option Fˣ} {x : F}
    (hx : x ∈ kpSelectedCutRegion n a) :
    kpSelectedCutCoordinate a x ∈ Metric.closedBall 0 1 := by
  cases a with
  | none => exact hx
  | some ξ =>
    have h : 1 < ‖x‖ := hx.1
    rw [kpSelectedCutCoordinate, Metric.mem_closedBall, dist_zero_right, norm_inv]
    exact (inv_lt_one_of_one_lt₀ h).le

end Cut

private local instance (w : InfinitePlace K) : MeasurableSpace w.Completion := borel _
private local instance (w : InfinitePlace K) : BorelSpace w.Completion := ⟨rfl⟩

variable (ν : ∀ v : S, Measure (FiniteCompletion K v.1))

/-- The measure on the inverse coordinate, including its Euler multiplier at `z = n * t`. -/
def kpSelectedEulerTailMeasure (n : ℕ) (j : KPSelectedProductIndex S)
    (a : Option (KPSelectedProductCompletion S j)ˣ) (t : ℝ) :
    Measure (KPSelectedProductCompletion S j) :=
  ENNReal.ofReal (kpSelectedEulerRatio S j ((n : ℂ) * (t : ℂ))).re •
    (kpSelectedCutMeasure (kpSelectedProductHaar S ν j) n (kpSelectedNormDegree S j) t a).map
      (kpSelectedCutCoordinate a)

theorem kpSelectedEulerTailMeasure_none (n : ℕ) (j : KPSelectedProductIndex S) (t : ℝ) :
    kpSelectedEulerTailMeasure S ν n j none t =
      ENNReal.ofReal (kpSelectedEulerRatio S j ((n : ℂ) * (t : ℂ))).re •
        (kpSelectedProductHaar S ν j).restrict (Metric.closedBall 0 1) := by
  rw [kpSelectedEulerTailMeasure, kpSelectedCutMeasure_none, kpSelectedCutCoordinate,
    Measure.map_id]

private theorem kpSelectedEulerTailMeasure_infinite (n : ℕ) (w : InfinitePlace K)
    (ξ : w.Completionˣ) {t : ℝ} (ht : 0 < t) :
    kpSelectedEulerTailMeasure S ν n (.inl w) (some ξ) t =
    kpArchEulerTailMeasure (kpSelectedInfiniteHaar w) (kpNormPowerTail n ξ) (w.mult : ℝ)
      (kpInfiniteGamma w) n t := by
  ext U hU
  let V : Set w.Completion := U
  have hV : MeasurableSet V := hU
  have hArch := kpArchEulerTailMeasure_apply (kpSelectedInfiniteHaar w) (kpNormPowerTail n ξ)
    (w.mult : ℝ) (kpInfiniteGamma w) n ht hV
  change (ENNReal.ofReal (kpArchEulerRatio (kpInfiniteGamma w) n t).re •
    Measure.map Inv.inv (((kpSelectedInfiniteHaar w).restrict (kpNormPowerTail n ξ)).withDensity
      fun x => (↑((‖x‖ ^ (-(w.mult : ℝ) - (w.mult : ℝ) * t)).toNNReal) : ℝ≥0∞))) V =
    (kpArchEulerTailMeasure _ _ _ _ _ _) V
  rw [hArch, Measure.smul_apply, smul_eq_mul, Measure.map_apply measurable_inv hV,
    withDensity_apply _ (measurable_inv hV), Measure.restrict_restrict (measurable_inv hV)]
  simp only [ENNReal.ofNNReal_toNNReal]

private theorem kpSelectedEulerTailMeasure_finite (n : ℕ) (v : S)
    (ξ : (FiniteCompletion K v.1)ˣ) {t : ℝ} (ht : 0 < t) :
    kpSelectedEulerTailMeasure S ν n (.inr v) (some ξ) t =
      kpFiniteUnitBallEulerTailMeasure v.1 (ν v) n ξ t := by
  rw [kpSelectedEulerTailMeasure, kpFiniteUnitBallEulerTailMeasure, ite_eq_left ht]
  simp only [kpSelectedEulerRatio, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    kpFiniteEulerRatio_ofReal, Complex.ofReal_re, kpSelectedProductHaar, kpSelectedNormDegree,
    kpSelectedCutCoordinate, kpSelectedCutMeasure, kpSelectedCutRegion, kpSelectedCutDensity,
    ENNReal.ofNNReal_toNNReal, one_mul]
  rfl

/-- The closed norm unit ball at each selected completion is compact. -/
theorem isCompact_kpSelectedClosedBall (j : KPSelectedProductIndex S) :
    IsCompact (Metric.closedBall (0 : KPSelectedProductCompletion S j) 1) := by
  rcases j with w | v
  · change IsCompact (Metric.closedBall (0 : w.Completion) 1)
    by_cases hw : w.IsReal
    · let e := (isometryEquivRealOfIsReal hw).symm
      have he : e 0 = 0 := (ringEquivRealOfIsReal hw).symm.map_zero
      rw [← he, ← e.image_closedBall]
      exact (isCompact_closedBall (0 : ℝ) 1).image e.continuous
    · let e := (isometryEquivComplexOfIsComplex (not_isReal_iff_isComplex.mp hw)).symm
      have he : e 0 = 0 := (ringEquivComplexOfIsComplex (not_isReal_iff_isComplex.mp hw)).symm.map_zero
      rw [← he, ← e.image_closedBall]
      exact (isCompact_closedBall (0 : ℂ) 1).image e.continuous
  · change IsCompact (Metric.closedBall (0 : FiniteCompletion K v.1) 1)
    simp only [Metric.closedBall, dist_zero_right, kpFiniteCompletion_unitBall]
    exact isCompact_adicCompletionIntegers K v.1

private theorem isFiniteMeasure_kpSelectedClosedBall [∀ v, (ν v).IsAddHaarMeasure]
    (j : KPSelectedProductIndex S) :
    IsFiniteMeasure ((kpSelectedProductHaar S ν j).restrict (Metric.closedBall 0 1)) := by
  have hc := isCompact_kpSelectedClosedBall S j
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  rcases j with w | v
  · change kpSelectedInfiniteHaar w (Metric.closedBall 0 1) < ∞
    by_cases hw : w.IsReal
    · let e := (isometryEquivRealOfIsReal hw).symm
      rw [kpSelectedInfiniteHaar, dite_eq_left hw, Measure.map_apply e.continuous.measurable
        measurableSet_closedBall]
      exact (e.toHomeomorph.isCompact_preimage.mpr hc).measure_lt_top
    · let e := (isometryEquivComplexOfIsComplex (not_isReal_iff_isComplex.mp hw)).symm
      rw [kpSelectedInfiniteHaar, dite_eq_right hw, Measure.map_apply e.continuous.measurable
        measurableSet_closedBall]
      let := complexStandardMeasure.isAddHaar
      exact (e.toHomeomorph.isCompact_preimage.mpr hc).measure_lt_top
  · change ν v (Metric.closedBall 0 1) < ∞
    exact (show IsCompact (Metric.closedBall (0 : FiniteCompletion K v.1) 1) from hc).measure_lt_top

theorem kpSelectedEulerTailMeasure_compl_closedBall (n : ℕ) (j : KPSelectedProductIndex S)
    (a : Option (KPSelectedProductCompletion S j)ˣ) (t : ℝ) :
    kpSelectedEulerTailMeasure S ν n j a t (Metric.closedBall 0 1)ᶜ = 0 := by
  let B : Set (KPSelectedProductCompletion S j) := Metric.closedBall 0 1
  have hB : MeasurableSet B := measurableSet_closedBall
  let g := kpSelectedCutCoordinate a
  have hg : Measurable g := measurable_kpSelectedCutCoordinate a
  have h : g ⁻¹' Bᶜ ∩ kpSelectedCutRegion n a = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hA⟩
    exact hx (kpSelectedCutCoordinate_mem_closedBall hA)
  change kpSelectedEulerTailMeasure S ν n j a t Bᶜ = 0
  rw [kpSelectedEulerTailMeasure, Measure.smul_apply, Measure.map_apply hg hB.compl,
    kpSelectedCutMeasure, withDensity_apply _ (hg hB.compl), Measure.restrict_restrict (hg hB.compl)]
  simp only [h, Measure.restrict_empty, lintegral_zero_measure, smul_zero]

/-- The compact piece has zero limiting mass. Each tail has the limiting mass of one
local power class and all the mass is supported on the closed norm unit ball after inversion. -/
def KPSelectedEulerTailStatement [∀ v, (ν v).IsAddHaarMeasure] : Prop :=
  ∀ (n : ℕ) [NeZero n], (primitiveRoots n K).Nonempty →
    (∀ v, ν v (v.1.adicCompletionIntegers K) = 1) →
    ∀ (j : KPSelectedProductIndex S) (a : Option (KPSelectedProductCompletion S j)ˣ),
      MeasurableSet (kpSelectedCutRegion n a) ∧
      (∀ t : ℝ, 0 < t →
        IsFiniteMeasure (kpSelectedCutMeasure (kpSelectedProductHaar S ν j) n
          (kpSelectedNormDegree S j) t a) ∧
        IsFiniteMeasure (kpSelectedEulerTailMeasure S ν n j a t)) ∧
      ∀ {U : Set (KPSelectedProductCompletion S j)}, IsOpen U → 0 ∈ U →
        Tendsto (fun t => (kpSelectedEulerTailMeasure S ν n j a t).real U)
          (𝓝[>] (0 : ℝ)) (𝓝 (a.elim 0 (fun _ => kpSelectedPowerClassMass S n j)))

private theorem isFiniteMeasure_cut_of_euler (n : ℕ) [NeZero n] (j : KPSelectedProductIndex S)
    (a : Option (KPSelectedProductCompletion S j)ˣ) {t : ℝ} (ht : 0 < t)
    (h : IsFiniteMeasure (kpSelectedEulerTailMeasure S ν n j a t)) :
    IsFiniteMeasure (kpSelectedCutMeasure (kpSelectedProductHaar S ν j) n
      (kpSelectedNormDegree S j) t a) := by
  let μ := kpSelectedCutMeasure (kpSelectedProductHaar S ν j) n (kpSelectedNormDegree S j) t a
  let g := kpSelectedCutCoordinate a
  have hR : ENNReal.ofReal (kpSelectedEulerRatio S j ((n : ℂ) * (t : ℂ))).re ≠ 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ne_eq, ENNReal.ofReal_eq_zero,
      not_le]
    exact (kpSelectedEulerRatio_ofReal S j
      (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) ht)).1
  have : IsFiniteMeasure (μ.map g) := ⟨by
    have hu := h.measure_univ_lt_top
    change (_ • μ.map g) univ < ∞ at hu
    rw [Measure.smul_apply, smul_eq_mul] at hu
    by_contra! htop
    simp [top_le_iff.mp htop, hR] at hu⟩
  exact Measure.isFiniteMeasure_of_map (measurable_kpSelectedCutCoordinate a).aemeasurable

set_option maxHeartbeats 450000 in
theorem kpSelectedEulerTail [∀ v, (ν v).IsAddHaarMeasure] : KPSelectedEulerTailStatement S ν := by
  intro n hn hζ hν j a
  have hn' : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  cases a with
  | none =>
    refine ⟨measurableSet_closedBall, ?_, ?_⟩
    · intro t ht
      rw [kpSelectedCutMeasure_none, kpSelectedEulerTailMeasure_none]
      let := isFiniteMeasure_kpSelectedClosedBall S ν j
      exact ⟨inferInstance, Measure.smul_finite _ ENNReal.ofReal_ne_top⟩
    · intro U hU h0
      simp_rw [kpSelectedEulerTailMeasure_none]
      rcases j with w | v
      · let μ := (kpSelectedInfiniteHaar w).restrict (Metric.closedBall 0 1)
        let V : Set w.Completion := U
        change Tendsto (fun t => (ENNReal.ofReal (kpArchEulerRatio (kpInfiniteGamma w) n t).re •
          μ).real V) (𝓝[>] 0) (𝓝 0)
        have h := (kpArchimedeanUnitBallTail n hn').2.2 μ V
        by_cases hw : w.IsReal
        · simpa only [kpInfiniteGamma, ite_eq_left hw] using h.1
        · simpa only [kpInfiniteGamma, ite_eq_right hw] using h.2
      · have hr' : Tendsto (fun t : ℝ => kpFiniteEulerRealRatio v.1 ((n : ℝ) * t))
            (𝓝[>] 0) (𝓝 0) := by
          apply Tendsto.comp (tendsto_kpFiniteEulerRealRatio v.1)
          have hc : Continuous (fun t : ℝ => (n : ℝ) * t) := continuous_const.mul continuous_id
          simpa only [mul_zero] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        have hmax := hr'.max (tendsto_const_nhds (x := (0 : ℝ)))
        let μ := (ν v).restrict (Metric.closedBall 0 1)
        let V : Set (FiniteCompletion K v.1) := U
        change Tendsto (fun t : ℝ => (ENNReal.ofReal (kpFiniteEulerRatio v.1 ((n : ℂ) * (t : ℂ))).re •
          μ).real V) (𝓝[>] 0) (𝓝 0)
        simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, kpFiniteEulerRatio_ofReal,
          Complex.ofReal_re, measureReal_ennreal_smul_apply,
          ENNReal.toReal_ofReal', max_self, zero_mul] using
          hmax.mul (tendsto_const_nhds (x := μ.real V))
  | some ξ =>
    have hfin (j : KPSelectedProductIndex S) (ξ : (KPSelectedProductCompletion S j)ˣ) :
        IsOpen (kpNormPowerTail n ξ) ∧
        (∀ t, 0 < t → IsFiniteMeasure (kpSelectedEulerTailMeasure S ν n j (some ξ) t)) ∧
        ∀ {U : Set (KPSelectedProductCompletion S j)}, IsOpen U → 0 ∈ U →
          Tendsto (fun t => (kpSelectedEulerTailMeasure S ν n j (some ξ) t).real U)
            (𝓝[>] (0 : ℝ)) (𝓝 (kpSelectedPowerClassMass S n j)) := by
      rcases j with w | v
      · obtain ⟨hA, hν', hlim⟩ := kpArchimedeanCompletionTail w n hn' ξ
        refine ⟨hA, fun t ht => ?_, fun {U} hU h0 => ?_⟩
        · rw [kpSelectedEulerTailMeasure_infinite S ν n w ξ ht]
          exact hν' t
        · refine (hlim hU h0).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          rw [kpSelectedEulerTailMeasure_infinite S ν n w ξ ht]
          rfl
      · obtain ⟨hA, hν', hlim⟩ := kpFiniteUnitBallEulerTail v.1 n hζ (ν v) (hν v) ξ
        refine ⟨hA, fun t ht => ?_, fun {U} hU h0 => ?_⟩
        · rw [kpSelectedEulerTailMeasure_finite S ν n v ξ ht]
          exact hν' t
        · refine (hlim hU h0).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          rw [kpSelectedEulerTailMeasure_finite S ν n v ξ ht]
          rfl
    obtain ⟨hA, hν', hlim⟩ := hfin j ξ
    exact ⟨hA.measurableSet, fun t ht => ⟨isFiniteMeasure_cut_of_euler S ν n j _ ht (hν' t ht),
      hν' t ht⟩, hlim⟩

end Langlands.KazhdanPatterson
