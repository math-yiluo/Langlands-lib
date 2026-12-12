import Langlands.BaseChange.CentralQuotientWindowMeasure
import Langlands.Analysis.Local.QuotientNormalizingFunction

/-! # The Weil formula restricted to an integer degree window -/

noncomputable section

namespace Langlands.QuotientIntegration

open MeasureTheory Set BaseChange
open scoped ENNReal

variable {E : Type*} [Group E] (o : E →* Multiplicative ℤ) (m : ℕ)
  (J : Subgroup E) [MeasurableSpace J] (μJ : Measure J)

/-- Volume inside `J` of the degree interval `[0,m)`. -/
def degreeWindowVolume : ℝ≥0∞ := μJ {j | j.val ∈ degreeWindow o m 0}

variable [TopologicalSpace E] (ho : Continuous fun x => (o x).toAdd) {m : ℕ}
  (hm : 0 < m) {z : J} (hz : (o z.val).toAdd = m)

include ho hm in
theorem degreeWindowVolume_pos [μJ.IsOpenPosMeasure] : 0 < degreeWindowVolume o m J μJ := by
  have hD : IsOpen (degreeWindow o m 0) :=
    (isOpen_discrete (Ico 0 (0 + (m : ℤ)))).preimage ho
  refine (hD.preimage continuous_subtype_val).measure_pos μJ ⟨1, ?_⟩
  simp [degreeWindow, hm]

variable [IsTopologicalGroup E] [BorelSpace J] [μJ.IsMulLeftInvariant]

include ho hm hz in
/-- The order of `x` shifts the window, preserving its mass since `z` supplies a period. -/
theorem measure_mul_mem_degreeWindow (x : E) :
    μJ {j | j.val * x ∈ degreeWindow o m 0} = degreeWindowVolume o m J μJ := by
  let w := o.comp J.subtype
  have hw : Measurable fun j => (w j).toAdd := (ho.comp continuous_subtype_val).measurable
  have h1 : {j : J | j.val * x ∈ degreeWindow o m 0} =
      univ ∩ degreeWindow w m (-(o x).toAdd) := by
    ext j
    simp only [degreeWindow, mem_ofPred_eq, map_mul, toAdd_mul, univ_inter, w,
      MonoidHom.comp_apply, Subgroup.coe_subtype]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega
  rw [h1]
  simpa only [univ_inter] using!
    measure_inter_degreeWindow_eq w hw hm (s := z) hz μJ MeasurableSet.univ
      (fun _ _ => Iff.rfl) (-(o x).toAdd) 0

variable [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (LeftQuotient J)]
  [BorelSpace (LeftQuotient J)] [μJ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μJ]
  {μE : Measure E} [IsFiniteMeasureOnCompacts μE] {ν : Measure (LeftQuotient J)}

include ho hm hz in
/-- Restricting to the degree window before passing to the left quotient multiplies the
compatible measure by the volume of the subgroup window. -/
theorem IsCompatible.map_restrict_degreeWindow (hJ : IsClosed (J : Set E))
    (hν : IsCompatible J μE μJ ν) :
    (μE.restrict (degreeWindow o m 0)).map (leftQuotientMap J) =
      degreeWindowVolume o m J μJ • ν := by
  let D := degreeWindow o m 0
  have hDm : MeasurableSet D := ho.measurable (MeasurableSet.of_discrete (s := Ico 0 (0 + (m : ℤ))))
  have hp := (leftQuotient_isOpenQuotientMap J).continuous.measurable
  ext C hC
  have hPm := hp hC
  rw [Measure.map_apply hp hC, Measure.restrict_apply hPm, Measure.smul_apply, smul_eq_mul]
  rw [← lintegral_indicator_one (hPm.inter hDm),
    hν.lintegral_eq_lintegral_quotientAverageENNReal hJ _
      (measurable_one.indicator (hPm.inter hDm)),
    ← lintegral_indicator_one hC, ← lintegral_const_mul _ (measurable_one.indicator hC)]
  refine lintegral_congr fun q => ?_
  induction q using Quotient.inductionOn with
  | h x =>
  rw [quotientAverageENNReal_mk]
  have hmk (h : J) : leftQuotientMap J (h.val * x) = leftQuotientMap J x := by
    apply Quotient.sound
    change QuotientGroup.rightRel J (h.val * x) x
    rw [QuotientGroup.rightRel_apply]
    simp [mul_inv_rev]
  have hind (h : J) : (leftQuotientMap J ⁻¹' C ∩ D).indicator 1 (h.val * x) =
      C.indicator (1 : LeftQuotient J → ℝ≥0∞) (Quotient.mk _ x) *
        D.indicator 1 (h.val * x) := by
    by_cases hc : Quotient.mk _ x ∈ C
    · have hc' : leftQuotientMap J (h.val * x) ∈ C := by rw [hmk]; exact hc
      by_cases hd : h.val * x ∈ D
      · simp [indicator_of_mem (show h.val * x ∈ leftQuotientMap J ⁻¹' C ∩ D from ⟨hc', hd⟩),
          indicator_of_mem hc, indicator_of_mem hd]
      · rw [indicator_of_notMem (fun hm => hd hm.2), indicator_of_notMem hd, mul_zero]
    · have hc' : leftQuotientMap J (h.val * x) ∉ C := by rw [hmk]; exact hc
      rw [indicator_of_notMem (fun hm => hc' hm.1), indicator_of_notMem hc, zero_mul]
  simp_rw [hind]
  have hDx : Measurable fun h : J => D.indicator (1 : E → ℝ≥0∞) (h.val * x) :=
    (measurable_one.indicator hDm).comp (continuous_subtype_val.mul continuous_const).measurable
  rw [lintegral_const_mul _ hDx, mul_comm]
  congr 1
  have hset : MeasurableSet {h : J | h.val * x ∈ D} :=
    hDm.preimage (continuous_subtype_val.mul continuous_const).measurable
  rw [← measure_mul_mem_degreeWindow o J μJ ho hm hz x, ← lintegral_indicator_one hset]
  rfl

end Langlands.QuotientIntegration
