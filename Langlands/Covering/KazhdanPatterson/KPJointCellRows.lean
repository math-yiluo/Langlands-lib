import Langlands.Covering.KazhdanPatterson.KPJointCellCutoff

/-! # Local Hilbert space rows and the cell diagonal -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Analysis.OperatorIdeals.KernelDiagonal
variable {X E F : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedAddCommGroup F]

namespace PeriodCells
variable (B : PeriodCells X) [BorelSpace X] [IsFiniteMeasure μ]

/-- Strong differentiation follows by applying the scalar cell theorem to
distances from a countable set dense in the essential range. -/
theorem ae_tendsto_average [NormedSpace ℝ E] [CompleteSpace E]
    {u : X → E} (hu : Integrable u μ) :
    ∀ᵐ x ∂μ, Tendsto (fun m => ⨍ y in cell B.sets m x, u y ∂μ) atTop (𝓝 (u x)) := by
  obtain ⟨s, ⟨c,hc,hs⟩,he⟩ := hu.aestronglyMeasurable.isSeparable_ae_range
  have ht : ∀ᵐ x ∂μ, ∀ z ∈ c, Tendsto (fun m => ⨍ y in cell B.sets m x, ‖u y - z‖ ∂μ)
      atTop (𝓝 ‖u x - z‖) := by
    refine (ae_ball_iff hc).2 fun z _ => ?_
    exact ae_tendsto_setAverage_cell μ B.measurable B.basis (hu.sub (integrable_const z)).norm
  filter_upwards [he, ht, ae_measure_cell_ne_zero (B := B.sets) μ] with x hx h hμ
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨z,hzc,hxz⟩ := Metric.mem_closure_iff.1 (hs hx) (ε / 2) (half_pos hε)
  rw [dist_eq_norm] at hxz
  filter_upwards [(h z hzc).eventually (gt_mem_nhds hxz)] with m hm
  let A := cell B.sets m x
  have hav : ‖(⨍ y in A, u y ∂μ) - z‖ ≤ ⨍ y in A, ‖u y - z‖ ∂μ := by
    have hsub := setAverage_fun_sub (s := A) hu.integrableOn
      (show IntegrableOn (fun _ : X => z) A μ from integrable_const z)
    rw [setAverage_const (hμ m) (measure_ne_top _ _) z] at hsub
    rw [← hsub]
    exact norm_integral_le_integral_norm _
  refine lt_of_le_of_lt (dist_triangle _ z _) ?_
  rw [dist_comm z, dist_eq_norm, dist_eq_norm]
  exact (add_lt_add (hav.trans_lt hm) hxz).trans_eq (add_halves ε)

variable [SecondCountableTopology X]

theorem ae_tendsto_average_local [NormedSpace ℝ E] [CompleteSpace E]
    {u : X → E} (hu : LocallyIntegrable u μ) :
    ∀ᵐ x ∂μ, Tendsto (fun m => ⨍ y in cell B.sets m x, u y ∂μ) atTop (𝓝 (u x)) := by
  obtain ⟨U,ho,hU,hi⟩ := hu.exists_nat_integrableOn
  have ht := ae_all_iff.2 fun n => B.ae_tendsto_average
    (integrable_indicator_iff (ho n).measurableSet |>.2 (hi n))
  filter_upwards [ht] with x hx
  obtain ⟨n,hn⟩ := Set.iUnion_eq_univ_iff.mp hU x
  obtain ⟨j,hj,hsub⟩ := B.basis x _ ((ho n).mem_nhds hn)
  have h := hx n
  rw [Set.indicator_of_mem hn] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop j] with m hm
  apply average_congr
  filter_upwards [ae_restrict_mem (measurableSet_cell B.measurable m x)] with y hy
  exact Set.indicator_of_mem (hsub (cell_subset hm hj hy)) _
end PeriodCells

variable [InnerProductSpace ℂ E] [CompleteSpace E] [InnerProductSpace ℂ F] [CompleteSpace F]
local notation "H" => Lp ℂ 2 μ

/-- A locally integrable Hilbert space valued row representing the adjoint of `A`
against each fixed vector. The exceptional set may depend on that vector. -/
def HasLocalRow (A : H →L[ℂ] E) (u : X → E) : Prop :=
  LocallyIntegrable u μ ∧ ∀ z : E, ⇑(A.adjoint z) =ᵐ[μ] fun x => inner ℂ (u x) z

variable [IsFiniteMeasure μ] {A : Lp ℂ 2 μ →L[ℂ] E} {u : X → E}

theorem HasLocalRow.indicator (h : HasLocalRow A u) {s : Set X} (hs : MeasurableSet s)
    (hi : IntegrableOn u s μ) :
    A (indicatorConstLp 2 hs (measure_ne_top μ _) (1 : ℂ)) = ∫ x in s, u x ∂μ := by
  apply ext_inner_left ℂ
  intro z
  rw [← A.adjoint_inner_left, ← inner_conj_symm, L2.inner_indicatorConstLp_one,
    ← integral_conj, ← integral_inner hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (h.2 z)] with x hx
  rw [hx, inner_conj_symm]

variable [SecondCountableTopology X] [BorelSpace X]

theorem HasLocalRow.tendsto (h : HasLocalRow A u) (B : PeriodCells X) :
    ∀ᵐ x ∂μ, Tendsto (fun m => A (B.vector μ m x)) atTop (𝓝 (u x)) := by
  filter_upwards [B.ae_tendsto_average_local h.1] with x hx
  obtain ⟨U,hU,hi⟩ := h.1 x
  obtain ⟨j,hj,hsub⟩ := B.basis x U hU
  refine hx.congr' ?_
  filter_upwards [eventually_gt_atTop j] with m hm
  rw [PeriodCells.vector, map_smul, h.indicator _ (hi.mono_set ((cell_subset hm hj).trans hsub)),
    setAverage_eq, Complex.coe_smul]

/-- A continuous pairing of two spectral factors can be evaluated on the
local rows, even if neither row is integrable on the whole space. -/
theorem PeriodCells.diagonal_of_pairing (B : PeriodCells X)
    {D : Lp ℂ 2 μ →L[ℂ] F} {v : X → F} (hu : HasLocalRow A u) (hv : HasLocalRow D v)
    {T : H →L[ℂ] H} {p : E × F → ℂ} (hp : Continuous p)
    (ht : ∀ a : H, inner ℂ a (T a) = p (A a,D a)) :
    B.diagonal T =ᵐ[μ] fun x => p (u x,v x) := by
  filter_upwards [hu.tendsto B,hv.tendsto B] with x hx hy
  apply Tendsto.limUnder_eq
  exact ((hp.tendsto _).comp (hx.prodMk_nhds hy)).congr' (Eventually.of_forall fun m => (ht _).symm)

end Langlands.KazhdanPatterson.RankTwoMoments
