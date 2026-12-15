import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.Real.Sqrt

/-! # Continuous majorants from integrable local suprema -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Langlands.Analysis

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Supremum over the points related to the argument. -/
def localSupremum (R : Y → Y → Prop) (b : Y → ℝ≥0∞) (y : Y) : ℝ≥0∞ :=
  ⨆ z, ⨆ (_ : R y z), b z

theorem measurable_localSupremum {R : Y → Y → Prop} (ho : IsOpen {p : Y × Y | R p.1 p.2})
    (b : Y → ℝ≥0∞) : Measurable (localSupremum R b) := by
  apply measurable_of_Ioi
  intro a
  apply IsOpen.measurableSet
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  change a < localSupremum R b y at hy
  simp only [localSupremum, lt_iSup_iff] at hy
  obtain ⟨z, hz, hb⟩ := hy
  have h := ho.preimage (continuous_id.prodMk (continuous_const (y := z)))
  filter_upwards [h.mem_nhds (show R y z from hz)] with u hu
  exact hb.trans_le (le_iSup_of_le z (le_iSup_of_le (show R u z from hu) le_rfl))

variable [NormalSpace Y] [ParacompactSpace Y] (μ : Measure Y) [μ.IsOpenPosMeasure]

/-- A finite integral of the local supremum gives a continuous integrable
majorant even if the original function is not measurable. -/
theorem exists_continuous_integrable_majorant {R : Y → Y → Prop}
    (ho : IsOpen {p : Y × Y | R p.1 p.2}) (hr : ∀ y, R y y) (b : Y → ℝ≥0∞)
    (hi : ∫⁻ y, localSupremum R b y ∂μ < ∞) :
    ∃ g : Y → ℝ, Continuous g ∧ Integrable g μ ∧ ∀ y, 0 ≤ g y ∧ b y ≤ ENNReal.ofReal (g y) := by
  let H := localSupremum R b
  let t := fun y => {c : ℝ | 0 ≤ c ∧ b y ≤ ENNReal.ofReal c ∧ ENNReal.ofReal c ≤ H y}
  have ht (y : Y) : Convex ℝ (t y) := by
    apply convex_iff_ordConnected.mpr
    constructor
    intro a ha c hc v hv
    exact ⟨ha.1.trans hv.1, ha.2.1.trans (ENNReal.ofReal_le_ofReal hv.1),
      (ENNReal.ofReal_le_ofReal hv.2).trans hc.2.2⟩
  have hl (x : Y) : ∃ c : ℝ, ∀ᶠ y in 𝓝 x, c ∈ t y := by
    obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds (show R x x from hr x))
    let W := U ∩ V
    have hW : W ∈ 𝓝 x := inter_mem hU hV
    let M := ⨆ y ∈ W, b y
    have hb (y : Y) (hy : y ∈ W) : M ≤ H y := by
      refine iSup₂_le fun z hz => le_iSup_of_le z (le_iSup_of_le ?_ le_rfl)
      exact hUV (show (y,z) ∈ U ×ˢ V from ⟨hy.1,hz.2⟩)
    have hd := Measure.dense_of_ae (ae_lt_top (measurable_localSupremum ho b) hi.ne)
    obtain ⟨z,hz,hf⟩ := mem_closure_iff_nhds.mp (hd x) W hW
    have hm : M < ∞ := (hb z hz).trans_lt hf
    refine ⟨M.toReal, ?_⟩
    filter_upwards [hW] with y hy
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    rw [ENNReal.ofReal_toReal hm.ne]
    exact ⟨le_iSup₂ (f := fun y (_ : y ∈ W) => b y) y hy, hb y hy⟩
  obtain ⟨g,hg⟩ := exists_continuous_forall_mem_convex_of_local_const ht hl
  refine ⟨g,g.continuous,⟨g.continuous.aestronglyMeasurable,?_⟩,fun y => ⟨(hg y).1,(hg y).2.1⟩⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => (hg y).1)).mpr
  exact lt_of_le_of_lt (lintegral_mono fun y => (hg y).2.2) hi

/-- For a finite measure one can bound the square root from above by a
continuous square-integrable function that is at least one. -/
theorem exists_continuous_square_integrable_majorant [IsFiniteMeasure μ]
    {R : Y → Y → Prop} (ho : IsOpen {p : Y × Y | R p.1 p.2}) (hr : ∀ y, R y y)
    (b : Y → ℝ≥0∞) (hi : ∫⁻ y, localSupremum R b y ∂μ < ∞) :
    ∃ g : Y → ℝ, Continuous g ∧ Integrable (fun y => g y ^ 2) μ ∧
      ∀ y, 1 ≤ g y ∧ b y ≤ ENNReal.ofReal (g y ^ 2) := by
  obtain ⟨g,hg,hg',hb⟩ := exists_continuous_integrable_majorant μ ho hr b hi
  have h (y : Y) : 1 ≤ g y + 1 := le_add_of_nonneg_left (hb y).1
  have he (y : Y) : Real.sqrt (g y + 1) ^ 2 = g y + 1 := Real.sq_sqrt (zero_le_one.trans (h y))
  refine ⟨fun y => Real.sqrt (g y + 1), (hg.add continuous_const).sqrt, ?_, fun y => ?_⟩
  · simp only [he]
    exact hg'.add (integrable_const _)
  · rw [he]
    exact ⟨Real.one_le_sqrt.mpr (h y), (hb y).2.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))⟩

end Langlands.Analysis
