import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Langlands.Analysis.OperatorTraceProof
import Langlands.Analysis.HilbertSchmidtBasisProof
import Langlands.Analysis.SphericalCoefficientBound

/-! # Spherical bounds on compact averages of trace coefficients -/

noncomputable section

open MeasureTheory Filter Set
open scoped InnerProductSpace Topology

set_option autoImplicit false

namespace Langlands.Analysis

open OperatorIdeals

private theorem integral_norm_series_le {X ι : Type*} [Nonempty X] [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : ι → X → ℂ) (hf : ∀ i, Continuous (f i))
    {u : ι → ℝ} (hu : Summable u) (hb : ∀ i x, ‖f i x‖ ≤ u i)
    (a : ℝ) (ha : ∀ i, (∫ x, ‖f i x‖ ∂μ) ≤ a * u i) :
    (∫ x, ‖∑' i, f i x‖ ∂μ) ≤ a * ∑' i, u i := by
  let F : ι → C(X, ℝ) := fun i => ⟨fun x => ‖f i x‖, (hf i).norm⟩
  have hs : Summable F := by
    obtain ⟨x⟩ := ‹Nonempty X›
    exact Summable.of_norm_bounded hu (fun i => (ContinuousMap.norm_le _
      ((norm_nonneg _).trans (hb i x))).mpr fun y => by
        simpa [F] using hb i y)
  have hI : Continuous (fun g : C(X, ℝ) => ∫ x, g x ∂μ) := by
    have h := continuous_integral.comp (ContinuousMap.toLp (E := ℝ) 1 μ ℝ).continuous
    exact h.congr fun g => integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (μ := μ) (𝕜 := ℝ) g)
  have hsum : (∫ x, (∑' i, F i) x ∂μ) ≤ a * ∑' i, u i := by
    apply le_of_tendsto_of_tendsto' (hI.continuousAt.tendsto.comp hs.hasSum)
      (tendsto_const_nhds.mul hu.hasSum)
    intro s
    simp only [Function.comp_apply, ContinuousMap.sum_apply, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => (F i).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
    exact Finset.sum_le_sum fun i _ => ha i
  have hc : Continuous (fun x => ∑' i, f i x) := continuous_tsum hf hu hb
  refine le_trans (integral_mono (hc.norm.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ((∑' i, F i).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) fun x => ?_) hsum
  rw [← ContinuousMap.tsum_apply hs]
  exact norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun i => hb i x) hu)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem traceClass_series (T : E →L[ℂ] E) (hT : IsTraceClass T) :
    ∃ (s : Set E) (v w : s → E), Summable (fun i => ‖v i‖ * ‖w i‖) ∧
      ∀ A : E →L[ℂ] E, operatorTrace (A.comp T) = ∑' i, ⟪w i, A (v i)⟫_ℂ := by
  obtain ⟨U, V, hU, hV, hfac⟩ := traceClassFactorization E T hT
  obtain ⟨s, b, hu⟩ := hU
  have hU : IsHilbertSchmidt U := ⟨s, b, hu⟩
  obtain ⟨t, c, hv⟩ := isHilbertSchmidt_adjoint V hV
  have hv' := (hilbertSchmidtBasisIndependence E E t s _ c b).1.mp hv
  refine ⟨s, fun i => U (b i), fun i => ContinuousLinearMap.adjoint V (b i), ?_, fun A => ?_⟩
  · apply Summable.of_nonneg_of_le (fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _)) _
      (hu.add hv')
    intro i
    nlinarith [sq_nonneg (‖U (b i)‖ - ‖ContinuousLinearMap.adjoint V (b i)‖)]
  · rw [(operatorTraceBasis E _ s b (isTraceClass_postcomp T A hT)).2, hfac,
      ← ContinuousLinearMap.comp_assoc,
      (hilbertSchmidtProductTrace E E s s V (A.comp U) b b hV
        (isHilbertSchmidt_postcomp U A hU)).2.2]
    simp only [traceIn, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {K : Subgroup G} [CompactSpace K] (ν : Measure K) [IsFiniteMeasure ν]
  (π : G →* (E →L[ℂ] E)) (hn : ∀ g v, ‖π g v‖ = ‖v‖)
  (hc : ∀ v, Continuous (fun g => π g v))

include hn hc in
/-- A compact double average bound for matrix coefficients gives the same bound,
up to a fixed factor, for a trace coefficient with a trace-class operator. -/
theorem exists_traceAverage_le_of_coefficient (φ : G → ℝ)
    (hφ : ∀ (v w : E) (x : G),
      compactSubgroupDoubleAverage ν (fun g => ‖⟪w, π g v⟫_ℂ‖) x ≤ φ x * ‖v‖ * ‖w‖)
    (T : E →L[ℂ] E) (hT : IsTraceClass T) :
    Continuous (fun g => operatorTrace ((π g).comp T)) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      compactSubgroupDoubleAverage ν (fun g => ‖operatorTrace ((π g).comp T)‖) x ≤ φ x * C := by
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  obtain ⟨s, v, w, hs, he⟩ := traceClass_series T hT
  let f (i : s) (g : G) := ⟪w i, π g (v i)⟫_ℂ
  have hf (i : s) : Continuous (f i) := continuous_const.inner (hc _)
  have hb (i : s) (g : G) : ‖f i g‖ ≤ ‖v i‖ * ‖w i‖ := by
    simpa only [hn, mul_comm] using norm_inner_le_norm (𝕜 := ℂ) (w i) (π g (v i))
  simp only [he]
  refine ⟨continuous_tsum hf hs hb, ∑' i, ‖v i‖ * ‖w i‖, tsum_nonneg (fun _ => mul_nonneg (norm_nonneg _)
    (norm_nonneg _)), fun x => ?_⟩
  let p : K × K → G := fun z => (z.1 : G) * x * (z.2 : G)
  have hp : Continuous p := by unfold p; fun_prop
  exact integral_norm_series_le (ν.prod ν) (fun i z => f i (p z))
    (fun i => (hf i).comp hp) hs (fun i z => hb i (p z)) (φ x)
    (fun i => by rw [← mul_assoc]; exact hφ (v i) (w i) x)

omit [CompleteSpace E] [CompactSpace K] in
include hn hc in
/-- The averaged coefficient inequality extends from a dense set in the second
entry of the inner product to all vectors. -/
theorem coefficientAverage_le_of_dense (φ : G → ℝ) {S : Set E} (hS : Dense S)
    (hφ : ∀ v ∈ S, ∀ (w : E) (x : G),
      compactSubgroupDoubleAverage ν (fun g => ‖⟪w, π g v⟫_ℂ‖) x ≤ φ x * ‖v‖ * ‖w‖)
    (v w : E) (x : G) :
    compactSubgroupDoubleAverage ν (fun g => ‖⟪w, π g v⟫_ℂ‖) x ≤ φ x * ‖v‖ * ‖w‖ := by
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  let p : K × K → G := fun z => (z.1 : G) * x * (z.2 : G)
  have hp : Continuous p := by unfold p; fun_prop
  let f (u : E) (z : K × K) := ‖⟪w, π (p z) u⟫_ℂ‖
  have h : Continuous (fun u => ∫ z, f u z ∂ν.prod ν) := by
    refine continuous_iff_continuousAt.mpr fun y => continuousAt_of_dominated
      (F := f) (bound := fun _ => ‖w‖ * (‖y‖ + 1)) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun u =>
        (continuous_const.inner ((hc u).comp hp)).norm.aestronglyMeasurable
    · filter_upwards [continuous_norm.continuousAt.eventually
        (gt_mem_nhds (show ‖y‖ < ‖y‖ + 1 by linarith))] with u hu
      refine ae_of_all _ fun z => ?_
      simp only [f, Real.norm_of_nonneg (norm_nonneg _)]
      apply (norm_inner_le_norm _ _).trans
      rw [hn]
      exact mul_le_mul_of_nonneg_left (le_of_lt hu) (norm_nonneg _)
    · exact ae_of_all _ fun z =>
        (continuous_const.inner (π (p z)).continuous).norm.continuousAt
  exact closure_minimal (fun u hu => hφ u hu w x)
    (isClosed_le h ((continuous_const.mul continuous_norm).mul continuous_const)) (hS v)

end Langlands.Analysis
