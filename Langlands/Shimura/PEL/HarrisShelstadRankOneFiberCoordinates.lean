import Langlands.Shimura.PEL.HarrisShelstadRankOneFiberInvariance
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # The rank-one fiber measure in axial and angular coordinates -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal Real

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

/-- Parameters with positive radius and angle in the polar chart. -/
def rankOneFiberPolarDomain (ε s : ℝ) : Set (ℝ × ℝ) :=
  {x : ℝ | 0 < ε * (s - x ^ 2)} ×ˢ Ioo (-π) π

/-- Axial and angular coordinates on the part of the fiber with its complex coordinate
in the slit plane. -/
def rankOneFiberPolarCoord (p : ℝ × ℂ) : ℝ × ℝ :=
  (p.1, p.2.arg)

theorem measurable_rankOneFiberPolarCoord : Measurable rankOneFiberPolarCoord :=
  measurable_fst.prodMk (Complex.measurable_arg.comp measurable_snd)

theorem isOpen_rankOneFiberPolarDomain (ε s : ℝ) :
    IsOpen (rankOneFiberPolarDomain ε s) :=
  (isOpen_lt continuous_const (continuous_const.mul
    (continuous_const.sub (continuous_id.pow 2)))).prod isOpen_Ioo

private theorem rankOneFiberPoint_mem_polarSource {ε s : ℝ} {a : ℝ × ℝ}
    (ha : a ∈ rankOneFiberPolarDomain ε s) :
    (Real.sqrt (ε * (s - a.1 ^ 2)), a.2) ∈ Complex.polarCoord.target := by
  rw [Complex.polarCoord_target]
  exact ⟨Real.sqrt_pos.2 ha.1, ha.2⟩

theorem rankOneFiberPolarCoord_leftInvOn (ε s : ℝ) :
    LeftInvOn rankOneFiberPolarCoord (rankOneFiberPoint ε s) (rankOneFiberPolarDomain ε s) := by
  intro a ha
  refine Prod.ext ?_ ?_
  · rfl
  · have h := congrArg Prod.snd
      (Complex.polarCoord.right_inv (rankOneFiberPoint_mem_polarSource ha))
    change (Complex.polarCoord.symm (Real.sqrt (ε * (s - a.1 ^ 2)), a.2)).arg = a.2
    simpa only [Complex.polarCoord_apply] using h

theorem rankOneFiberPoint_image {ε s : ℝ} (hε : ε ^ 2 = 1) {S : Set (ℝ × ℝ)}
    (hS : S ⊆ rankOneFiberPolarDomain ε s) :
    rankOneFiberPoint ε s '' S =
      {p : ℝ × ℂ | rankOneQuadraticForm ε p = s ∧ p.2 ∈ Complex.polarCoord.source} ∩
        rankOneFiberPolarCoord ⁻¹' S := by
  ext p
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨rankOneQuadraticForm_fiberPoint ε s a hε (hS ha).1.le, ?_⟩, ?_⟩
    · exact Complex.polarCoord.map_target (rankOneFiberPoint_mem_polarSource (hS ha))
    · change rankOneFiberPolarCoord (rankOneFiberPoint ε s a) ∈ S
      rwa [rankOneFiberPolarCoord_leftInvOn ε s (hS ha)]
  · rintro ⟨⟨hlevel, hslit⟩, hcoord⟩
    have hrad : ε * (s - p.1 ^ 2) = ‖p.2‖ ^ 2 := by
      rw [← hlevel, rankOneQuadraticForm, Complex.normSq_eq_norm_sq]
      linear_combination (‖p.2‖ ^ 2) * hε
    refine ⟨rankOneFiberPolarCoord p, hcoord, Prod.ext rfl ?_⟩
    change Complex.polarCoord.symm (Real.sqrt (ε * (s - p.1 ^ 2)), p.2.arg) = p.2
    rw [hrad, Real.sqrt_sq (norm_nonneg _), ← Complex.polarCoord_apply]
    exact Complex.polarCoord.left_inv hslit

theorem measurableSet_rankOneFiberPoint_image {ε s : ℝ} (hε : ε ^ 2 = 1)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (hD : S ⊆ rankOneFiberPolarDomain ε s) :
    MeasurableSet (rankOneFiberPoint ε s '' S) := by
  rw [rankOneFiberPoint_image hε hD]
  exact ((isClosed_eq (continuous_rankOneQuadraticForm ε) continuous_const).measurableSet.inter
    (measurable_snd Complex.polarCoord.open_source.measurableSet)).inter
      (measurable_rankOneFiberPolarCoord hS)

/-- The fiber mass of a measurable set in axial and angular coordinates is half its area. -/
def HarrisShelstadRankOneFiberCoordinatesStatement : Prop :=
  ∀ ε s : ℝ, ε ^ 2 = 1 → ∀ S : Set (ℝ × ℝ), MeasurableSet S →
    S ⊆ rankOneFiberPolarDomain ε s →
    rankOneFiberMeasure ε s (rankOneFiberPoint ε s '' S) = (2 : ℝ≥0∞)⁻¹ * volume S

theorem harrisShelstadRankOneFiberCoordinates : HarrisShelstadRankOneFiberCoordinatesStatement := by
  intro ε s hε S hS hD
  have hF : Continuous (rankOneFiberPoint ε s) :=
    (continuous_rankOneFiberPoint ε).comp (continuous_const.prodMk continuous_id)
  have hM := measurableSet_rankOneFiberPoint_image hε hS hD
  rw [rankOneFiberMeasure, Measure.smul_apply, Measure.map_apply hF.measurable hM,
    Measure.restrict_apply (hF.measurable hM), smul_eq_mul]
  change (2 : ℝ≥0∞)⁻¹ * volume
    (rankOneFiberPoint ε s ⁻¹' (rankOneFiberPoint ε s '' S) ∩ rankOneFiberPolarDomain ε s) = _
  rw [(rankOneFiberPolarCoord_leftInvOn ε s).injOn.preimage_image_inter hD]

theorem measureReal_rankOneFiberPoint_image {ε s : ℝ} (hε : ε ^ 2 = 1)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (hD : S ⊆ rankOneFiberPolarDomain ε s) :
    (rankOneFiberMeasure ε s).real (rankOneFiberPoint ε s '' S) = (2 : ℝ)⁻¹ * volume.real S := by
  rw [measureReal_def, harrisShelstadRankOneFiberCoordinates ε s hε S hS hD, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, measureReal_def]

end Langlands.Shimura.KottwitzReal
