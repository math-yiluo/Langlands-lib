import Langlands.Covering.AdeleCovolumeDomain

/-! # The covolume-one additive Haar measure on the adeles -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open MeasureTheory Set Topology Langlands.Global NumberField
open scoped ENNReal

universe u

variable (K : Type u) [Field K] [NumberField K]

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
private local instance : T2Space (Adeles K) := adeles_t2Space K

/-- Additive Haar measure on the adeles, scaled to give the selected fundamental
domain of the principal adeles mass one. -/
def adeleCovolumeHaar : Measure (Adeles K) :=
  let μ : Measure (Adeles K) := Measure.addHaar
  (μ (adeleCovolumeDomain K))⁻¹ • μ

theorem isCovolumeOneAdeleHaar_adeleCovolumeHaar :
    IsCovolumeOneAdeleHaar (adeleCovolumeHaar K) := by
  let : Countable K := numberField_countable K
  let : Countable (principalAdeles K) :=
    (Set.countable_range (Langlands.Global.diagonal K)).to_subtype
  let μ : Measure (Adeles K) := Measure.addHaar
  have : μ.IsAddHaarMeasure := by
    dsimp [μ]
    infer_instance
  have hpos : μ (adeleCovolumeDomain K) ≠ 0 :=
    (isAddFundamentalDomain_adeleCovolumeDomain K μ).measure_ne_zero (NeZero.ne μ)
  have hfin : μ (adeleCovolumeDomain K) ≠ ∞ :=
    ne_top_of_le_ne_top (isCompact_closure_adeleCovolumeDomain K).measure_lt_top.ne
      (measure_mono subset_closure)
  refine ⟨Measure.IsAddHaarMeasure.smul μ (by simpa using hfin) (by simpa using hpos),
    adeleCovolumeDomain K, isAddFundamentalDomain_adeleCovolumeDomain K _, ?_⟩
  change ((μ (adeleCovolumeDomain K))⁻¹ • μ) (adeleCovolumeDomain K) = 1
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos hfin]

end Langlands.Covering.GenuineAutomorphic
