import Langlands.Covering.KazhdanPatterson.KPJointCellDiagonal

/-! # A cutoff trace limit by subtraction on shrinking cells -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace
namespace Langlands.KazhdanPatterson.RankTwoMoments.PeriodCells
open Langlands.Analysis.OperatorIdeals KernelDiagonal
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (B : PeriodCells X)
    {μ : Measure X} [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- Diagonal from the matrix coefficients of normalized cell indicators.
The formula is used where convergence holds almost everywhere. -/
def diagonal (T : H →L[ℂ] H) (x : X) : ℂ :=
  limUnder atTop fun m => inner ℂ (B.vector μ m x) (T (B.vector μ m x))

private theorem action_vector {T : H →L[ℂ] H} {K : X → X → ℂ}
    (hT : ∀ v : H, ⇑(T v) =ᵐ[μ] fun y => ∫ z, K y z * v z ∂μ) (x : X) (m : ℕ) :
    ⇑(T (B.vector μ m x)) =ᵐ[μ] fun y => ⨍ z in cell B.sets m x, K y z ∂μ := by
  let A := cell B.sets m x
  have ha := measurableSet_cell B.measurable m x
  let v : H := indicatorConstLp 2 ha (measure_ne_top μ _) (1 : ℂ)
  have hv : ⇑v =ᵐ[μ] A.indicator (fun _ => 1) := indicatorConstLp_coeFn
  rw [vector, map_smul]
  refine (Lp.coeFn_smul _ (T v) |>.trans ?_)
  filter_upwards [hT v] with y hy
  change (((μ.real A)⁻¹ : ℝ) : ℂ) * (T v) y = _
  rw [hy, setAverage_eq, Complex.real_smul, ← integral_indicator ha]
  congr 1
  apply integral_congr_ae
  filter_upwards [hv] with z hz
  change K y z * v z = A.indicator (K y) z
  by_cases h : z ∈ A <;> simp [hz, h]

/-- For a continuous kernel with integrable rows, the diagonal is recovered
by the shrinking cells. Only points in non-null cells are needed. -/
theorem kernel_limit {T : H →L[ℂ] H} {K : X → X → ℂ}
    (hT : ∀ v : H, ⇑(T v) =ᵐ[μ] fun y => ∫ z, K y z * v z ∂μ)
    (hc : Continuous (Function.uncurry K)) (hi : ∀ y, Integrable (K y) μ) :
    ∀ᵐ x ∂μ, Tendsto (fun m => inner ℂ (B.vector μ m x) (T (B.vector μ m x)))
      atTop (𝓝 (K x x)) := by
  filter_upwards [ae_measure_cell_ne_zero (B := B.sets) μ] with x hx
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hV := Metric.tendsto_nhds.1 (hc.tendsto (x, x)) (ε / 2) (half_pos hε)
  rw [nhds_prod_eq] at hV
  obtain ⟨U,hU,hUV⟩ := Filter.mem_prod_self_iff.1 hV
  obtain ⟨n,hxn,hn⟩ := B.basis x U hU
  filter_upwards [eventually_gt_atTop n] with m hm
  have hA := measurableSet_cell B.measurable m x
  have hu := (cell_subset hm hxn).trans hn
  have havg {f : X → ℂ} := (convex_closedBall (K x x) (ε / 2)).set_average_mem
    Metric.isClosed_closedBall (f := f) (hx m) (measure_ne_top _ _)
  rw [inner_vector]
  refine lt_of_le_of_lt (Metric.mem_closedBall.mp ?_) (half_lt_self hε)
  refine havg ?_ ((Lp.memLp _).integrable (by norm_num)).integrableOn
  filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae (B.action_vector hT x m)] with y hy he
  rw [he]
  refine havg ?_ (hi y).integrableOn
  filter_upwards [ae_restrict_mem hA] with z hz
  exact Metric.mem_closedBall.mpr (show dist (K y z) (K x x) < ε / 2 from
    hUV (show (y,z) ∈ U ×ˢ U from ⟨hu hy, hu hz⟩)).le

variable [BorelSpace X]

/-- In a decomposition of the integral operator as a trace-class operator
and `Q`, the complementary cell limit exists and gives the remaining diagonal. -/
theorem split {T S Q : H →L[ℂ] H} {K : X → X → ℂ}
    (hT : ∀ v : H, ⇑(T v) =ᵐ[μ] fun y => ∫ z, K y z * v z ∂μ)
    (hc : Continuous (Function.uncurry K)) (hi : ∀ y, Integrable (K y) μ)
    (hs : IsTraceClass S) (he : T = S + Q) :
    ∃ d : X → ℂ, Integrable d μ ∧ (∫ x, d x ∂μ) = operatorTrace S ∧
      ∀ᵐ x ∂μ, Tendsto (fun m => inner ℂ (B.vector μ m x) (Q (B.vector μ m x)))
        atTop (𝓝 (K x x - d x)) := by
  obtain ⟨d,hd,htr,hd'⟩ := B.trace_diagonal S hs
  refine ⟨d,hd,htr,?_⟩
  filter_upwards [B.kernel_limit hT hc hi, hd'] with x hx hy
  refine (hx.sub hy).congr' (Eventually.of_forall fun m => ?_)
  simp only [he, add_apply, inner_add_right, add_sub_cancel_left]

/-- The difference of cutoff integrals tends to the trace as soon as the
omitted volume tends to zero. No monotonicity of the cutoffs is required. -/
theorem cutoff [T2Space X] {T S Q : H →L[ℂ] H} {K : X → X → ℂ}
    (hT : ∀ v : H, ⇑(T v) =ᵐ[μ] fun y => ∫ z, K y z * v z ∂μ)
    (hc : Continuous (Function.uncurry K)) (hi : ∀ y, Integrable (K y) μ)
    (hs : IsTraceClass S) (he : T = S + Q)
    {ι : Type*} {l : Filter ι} {D : ι → Set X} (hm : ∀ i, MeasurableSet (D i))
    (hk : ∀ i, IsCompact (D i)) (ho : Tendsto (fun i => μ (D i)ᶜ) l (𝓝 0)) :
    Tendsto (fun i => (∫ x in D i, K x x ∂μ) - ∫ x in D i, B.diagonal Q x ∂μ)
      l (𝓝 (operatorTrace S)) := by
  obtain ⟨d,hd,htr,hlim⟩ := B.split hT hc hi hs he
  have heq : B.diagonal Q =ᵐ[μ] fun x => K x x - d x := hlim.mono fun _ h => h.limUnder_eq
  have ht := hd.tendsto_setIntegral_nhds_zero (s := fun i => (D i)ᶜ) ho
  have ht' := tendsto_const_nhds (x := ∫ x, d x ∂μ) |>.sub ht
  rw [sub_zero, htr] at ht'
  refine ht'.congr' (Eventually.of_forall fun i => ?_)
  have hi' : IntegrableOn (fun x => K x x) (D i) μ :=
    (hc.comp (continuous_id.prodMk continuous_id)).continuousOn.integrableOn_compact (hk i)
  dsimp only
  rw [integral_congr_ae (ae_restrict_of_ae (s := D i) heq), integral_sub hi' hd.integrableOn,
    sub_sub_cancel, ← htr, ← integral_add_compl (hm i) hd, add_sub_cancel_right]

end Langlands.KazhdanPatterson.RankTwoMoments.PeriodCells
