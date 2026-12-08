import Langlands.Analysis.CompactTestCompleteness
import Langlands.Analysis.ManifoldChartTests
import Langlands.Analysis.OperatorTraceProof
import Langlands.Representation.Archimedean.HarishChandraCompactTypeApproximationTrace
import Mathlib.Analysis.LocallyConvex.Barrelled

/-! # Distribution continuity of trace-class integrated actions -/

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped BigOperators ContDiff Distributions InnerProductSpace Manifold NNReal Topology

set_option autoImplicit false

namespace Langlands.Archimedean.IrreducibleUnitaryHilbertRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace H G] [LieGroup I ∞ G] [MeasurableSpace G] [BorelSpace G] {K : Subgroup G}
  (π : IrreducibleUnitaryHilbertRepresentation G K) (μ : Measure G) [μ.IsHaarMeasure]

/-- The trace of the integrated action as a linear functional when all smooth tests
act by trace-class operators. -/
def characterTraceLinear (hTrace : ∀ f, IsTraceClass (π.integratedAction I μ f)) :
    ManifoldTestFunction I G →ₗ[ℂ] ℂ where
  toFun f := operatorTrace (π.integratedAction I μ f)
  map_add' f g := by
    change operatorTrace (π.integratedActionLinear I μ (f + g)) = _
    rw [map_add]
    exact operatorTrace_add _ _ (hTrace f) (hTrace g)
  map_smul' c f := by
    change operatorTrace (π.integratedActionLinear I μ (c • f)) = _
    rw [map_smul]
    exact operatorTrace_smul c _ (hTrace f)

omit [I.Boundaryless] in
@[simp]
theorem characterTraceLinear_apply (hTrace : ∀ f, IsTraceClass (π.integratedAction I μ f))
    (f : ManifoldTestFunction I G) :
    π.characterTraceLinear I μ hTrace f = operatorTrace (π.integratedAction I μ f) := rfl

omit [I.Boundaryless] in
private theorem norm_integratedAction_ofChartTest_le (x : G) (L : Compacts E)
    (hL : (L : Set E) ⊆ (extChartAt I x).target) (g : 𝓓_{L}(E, ℂ)) :
    ‖π.integratedAction I μ (ManifoldTestFunction.ofChartTest I x L hL g)‖ ≤
      μ.real ((extChartAt I x).symm '' (L : Set E)) *
        ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ L 0 g := by
  let S := (extChartAt I x).symm '' (L : Set E)
  let f := ManifoldTestFunction.ofChartTest I x L hL g
  let C := ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ L 0 g
  have hS : IsCompact S := ManifoldTestFunction.isCompact_chartTestSupport I x L hL
  have hnorm := π.norm_integratedAction_sub_le I μ f 0
  change ‖π.integratedActionLinear I μ f - π.integratedActionLinear I μ 0‖ ≤
    ∫ y, ‖(f : G → ℂ) y - 0‖ ∂μ at hnorm
  simp only [map_zero, sub_zero] at hnorm
  refine hnorm.trans ?_
  calc
    (∫ y, ‖(f : G → ℂ) y‖ ∂μ) ≤ ∫ y, S.indicator (fun _ => C) y ∂μ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        ((integrableOn_const hS.measure_ne_top).integrable_indicator hS.measurableSet)
      refine Eventually.of_forall fun y => ?_
      change ‖(f : G → ℂ) y‖ ≤ S.indicator (fun _ => C) y
      by_cases hy : y ∈ S
      · have hx : y ∈ (extChartAt I x).source := by
          obtain ⟨z, hz, rfl⟩ := hy
          exact (extChartAt I x).map_target (hL hz)
        change ‖(ManifoldTestFunction.ofChartTest I x L hL g : G → ℂ) y‖ ≤ _
        rw [indicator_of_mem hy, ManifoldTestFunction.ofChartTest_apply, indicator_of_mem hx]
        exact ContDiffMapSupportedIn.norm_apply_le_seminorm ℂ
      · rw [indicator_of_notMem hy,
          image_eq_zero_of_notMem_tsupport (fun h =>
            hy (ManifoldTestFunction.tsupport_ofChartTest_subset I x L hL g h)), norm_zero]
    _ = μ.real S * C := by
      rw [integral_indicator hS.measurableSet, setIntegral_const, smul_eq_mul]

private def integratedActionOnChartTests (x : G) (L : Compacts E)
    (hL : (L : Set E) ⊆ (extChartAt I x).target) :
    𝓓_{L}(E, ℂ) →L[ℂ] (π.Space →L[ℂ] π.Space) where
  toLinearMap := (π.integratedActionLinear I μ).comp (ManifoldTestFunction.ofChartTest I x L hL)
  cont := by
    refine (ContDiffMapSupportedIn.withSeminorms ℂ E ℂ ⊤ L).continuous_normedSpace_rng
      (π.Space →L[ℂ] π.Space) _ ?_
    refine ⟨{0}, ⟨μ.real ((extChartAt I x).symm '' (L : Set E)), ENNReal.toReal_nonneg⟩, ?_⟩
    rw [Finset.sup_singleton]
    exact norm_integratedAction_ofChartTest_le I π μ x L hL

omit [FiniteDimensional ℝ E] in
private theorem bound_operatorTrace_onCompactTests {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {L : Compacts E}
    (T : 𝓓_{L}(E, ℂ) →L[ℂ] (V →L[ℂ] V)) (hT : ∀ g, IsTraceClass (T g)) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ g : 𝓓_{L}(E, ℂ),
      ‖operatorTrace (T g)‖ ≤ C * ∑ j ∈ Finset.range (N + 1), N[ℂ]_{L, j} g := by
  classical
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ V
  let : BaireSpace 𝓓_{L}(E, ℂ) := baireSpace_compactSmoothTests L
  let d (i : ι) : 𝓓_{L}(E, ℂ) →L[ℂ] ℂ :=
    (innerSL ℂ (b i)).comp ((ContinuousLinearMap.apply ℂ V (b i)).comp T)
  let p (s : Finset ι) : 𝓓_{L}(E, ℂ) →L[ℂ] ℂ := ∑ i ∈ s, d i
  have hp (s : Finset ι) (g : 𝓓_{L}(E, ℂ)) :
      p s g = ∑ i ∈ s, d i g := by simp [p]
  have hs (g : 𝓓_{L}(E, ℂ)) :
      Summable (fun i : ι => ‖d i g‖) ∧ operatorTrace (T g) = ∑' i : ι, d i g :=
    operatorTraceBasis V (T g) ι b (hT g)
  have hlim (g : 𝓓_{L}(E, ℂ)) :
      Tendsto (fun s => p s g) atTop (𝓝 (operatorTrace (T g))) := by
    simpa only [hp, (hs g).2, HasSum, SummationFilter.unconditional_filter]
      using (hs g).1.of_norm.hasSum
  let q : Unit → Seminorm ℂ ℂ := fun _ => normSeminorm ℂ ℂ
  have hq : WithSeminorms q := norm_withSeminorms ℂ ℂ
  have hBound (k : Unit) (g : 𝓓_{L}(E, ℂ)) :
      BddAbove (range fun s => q k (p s g)) := by
    refine ⟨∑' i : ι, ‖d i g‖, ?_⟩
    rintro _ ⟨s, rfl⟩
    change ‖p s g‖ ≤ _
    rw [hp]
    exact (norm_sum_le _ _).trans ((hs g).1.sum_le_tsum s (fun i _ => norm_nonneg (d i g)))
  have hEqui := hq.banach_steinhaus (𝓕 := p) hBound
  obtain ⟨a, ha, hpa⟩ :=
    ((hq.uniformEquicontinuous_iff_exists_continuous_seminorm
      (ContinuousLinearMap.toLinearMap ∘ p)).1 hEqui) ()
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_sum_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℂ E ℂ ⊤ L) a ha
  refine ⟨s.sup id, C, C.2, fun g => ?_⟩
  have htrace : ‖operatorTrace (T g)‖ ≤ a g :=
    le_of_tendsto ((hlim g).norm) (Eventually.of_forall fun t => hpa t g)
  calc
    _ ≤ a g := htrace
    _ ≤ (C : ℝ) * ∑ j ∈ s, N[ℂ]_{L, j} g := by
      let r := ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ L
      have hsum : (∑ j ∈ s, r j) g = ∑ j ∈ s, r j g := by
        change FunLike.coeAddMonoidHom _ _ _ (∑ j ∈ s, r j) g = _
        rw [map_sum, Finset.sum_apply]
        rfl
      have h := hC g
      change a g ≤ (C • ∑ j ∈ s, r j) g at h
      simpa only [smul_apply, NNReal.smul_def, smul_eq_mul, hsum] using h
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ C.2
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun j hj => Finset.mem_range_succ_iff.2 (Finset.le_sup (f := id) hj)
      · exact fun j _ _ => apply_nonneg _ _

/-- If the integrated action is trace class for each manifold test, its trace is
a distribution in the chart derivative seminorms. -/
theorem isDistribution_characterTraceLinear
    (hTrace : ∀ f, IsTraceClass (π.integratedAction I μ f)) :
    ManifoldTestFunction.IsDistribution (π.characterTraceLinear I μ hTrace) := by
  intro x L hL hTarget
  let T := integratedActionOnChartTests I π μ x ⟨L, hL⟩ hTarget
  have hT (g : 𝓓_{⟨L, hL⟩}(E, ℂ)) : IsTraceClass (T g) :=
    hTrace (ManifoldTestFunction.ofChartTest I x ⟨L, hL⟩ hTarget g)
  obtain ⟨N, C, hC, hbound⟩ := bound_operatorTrace_onCompactTests T hT
  refine ⟨N, C, hC, fun f hf => ?_⟩
  let g := ManifoldTestFunction.toChartTest I x ⟨L, hL⟩ hTarget f hf
  have heq : ManifoldTestFunction.ofChartTest I x ⟨L, hL⟩ hTarget g = f :=
    ManifoldTestFunction.ofChartTest_toChartTest I x ⟨L, hL⟩ hTarget f hf
  have h : ‖π.characterTraceLinear I μ hTrace
        (ManifoldTestFunction.ofChartTest I x ⟨L, hL⟩ hTarget g)‖ ≤
      C * ∑ j ∈ Finset.range (N + 1), N[ℂ]_{⟨L, hL⟩, j} g := hbound g
  rw [heq] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hC)
  exact ManifoldTestFunction.seminorm_toChartTest_le I x ⟨L, hL⟩ hTarget f hf j

end Langlands.Archimedean.IrreducibleUnitaryHilbertRepresentation
