import Mathlib.Analysis.Convex.Integral
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Pointwise bounds from finite-dimensional families of local integrals -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Langlands.Analysis

variable {X Y : Type*}

/-- The subspace of scalar functions bounded by a constant multiple of a given weight. -/
def functionsBoundedBy (w : X → ℝ) : Submodule ℂ (X → ℂ) where
  carrier := {f | ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * w x}
  zero_mem' := ⟨0, le_rfl, by simp⟩
  add_mem' := by
    rintro f g ⟨C, hC, h⟩ ⟨D, hD, k⟩
    refine ⟨C + D, add_nonneg hC hD, fun x => ?_⟩
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h x) (k x))
  smul_mem' := by
    rintro a f ⟨C, hC, h⟩
    refine ⟨‖a‖ * C, by positivity, fun x => ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h x) (norm_nonneg _)

variable [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]

/-- If the local integrals over arbitrarily small compact neighborhoods belong to one
finite-dimensional space, the values at the centre are uniformly controlled by integrals
of the norms over any fixed compact neighborhood. -/
theorem exists_localIntegral_bound (F : X → Y → ℂ) (hF : ∀ x, Continuous (F x)) (y : Y)
    (V : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ V]
    (hV : ∀ U ∈ 𝓝 y, ∃ s ⊆ U, IsCompact s ∧ s ∈ 𝓝 y ∧ (fun x => ∫ t in s, F x t ∂μ) ∈ V)
    {K : Set Y} (hK : IsCompact K) (hKy : K ∈ 𝓝 y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖F x y‖ ≤ C * ∫ t in K, ‖F x t‖ ∂μ := by
  let w (x : X) := ∫ t in K, ‖F x t‖ ∂μ
  let W := V ⊓ functionsBoundedBy w
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le (show W ≤ V from inf_le_left)
  let A (s : Set Y) (x : X) := ⨍ t in s, F x t ∂μ
  let good := {s : Set Y | IsCompact s ∧ s ∈ 𝓝 y ∧ (fun x => ∫ t in s, F x t ∂μ) ∈ V}
  let l := (𝓝 y).smallSets ⊓ 𝓟 good
  have : l.NeBot := frequently_iff_neBot.mp (frequently_smallSets.mpr hV)
  have hsmall (U : Set Y) (hU : U ∈ 𝓝 y) : ∀ᶠ s in l, s ⊆ U :=
    (eventually_smallSets.mpr ⟨U, hU, fun _ hs => hs⟩).filter_mono inf_le_left
  have hgood : ∀ᶠ s in l, s ∈ good := (eventually_mem_set.mpr (mem_principal_self good)).filter_mono inf_le_right
  have hlim : Tendsto A l (𝓝 fun x => F x y) := by
    refine tendsto_pi_nhds.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hball := (hF x).continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds (F x y) (half_pos hε))
    filter_upwards [hgood, hsmall _ hball] with s hs hsub
    have hc := hs.1
    have hpos := μ.measure_pos_of_mem_nhds hs.2.1
    have hm := (convex_closedBall (F x y) (ε / 2)).set_average_mem Metric.isClosed_closedBall
      hpos.ne' hc.measure_lt_top.ne (f := F x)
      ((ae_restrict_mem hc.measurableSet).mono fun _ ht => hsub ht)
      ((hF x).continuousOn.integrableOn_compact hc)
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hm) (half_lt_self hε)
  have hm : ∀ᶠ s in l, A s ∈ W := by
    filter_upwards [hgood, hsmall K hKy] with s hs hsub
    have hi : (fun x => ∫ t in s, F x t ∂μ) ∈ W := by
      refine ⟨hs.2.2, 1, zero_le_one, fun x => ?_⟩
      rw [one_mul]
      exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_set
        ((hF x).norm.continuousOn.integrableOn_compact hK)
        (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ ht => hsub ht))
    have he : A s = (μ.real s)⁻¹ • (fun x => ∫ t in s, F x t ∂μ) := by
      funext x
      exact setAverage_eq _ _ _
    rw [he]
    exact W.smul_of_tower_mem _ hi
  exact (W.closed_of_finiteDimensional.mem_of_tendsto hlim hm).2

end Langlands.Analysis
