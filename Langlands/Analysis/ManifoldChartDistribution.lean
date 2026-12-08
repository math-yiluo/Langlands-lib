import Langlands.Analysis.ManifoldChartTests
import Mathlib.Analysis.Distribution.TestFunction

/-! # Restriction of a manifold distribution to a chart -/

noncomputable section

open Set Function TopologicalSpace ContDiffMapSupportedIn
open scoped ContDiff Distributions Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Analysis.ManifoldTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  (x : M)

/-- The extended chart target, regarded as an open set in the model space. -/
def openChartTarget : Opens E :=
  ⟨(extChartAt I x).target, isOpen_extChartAt_target x⟩

private def extendOpenChartTest (g : 𝓓(openChartTarget I x, ℂ)) : ManifoldTestFunction I M :=
  let K : Compacts E := ⟨tsupport (g : E → ℂ), g.hasCompactSupport.isCompact⟩
  ofChartTest I x K g.tsupport_subset
    (ContDiffMapSupportedIn.of_support_subset g.contDiff (subset_tsupport _))

private theorem extendOpenChartTest_apply (g : 𝓓(openChartTarget I x, ℂ)) (p : M) :
    (extendOpenChartTest I x g : M → ℂ) p =
      (extChartAt I x).source.indicator ((g : E → ℂ) ∘ extChartAt I x) p :=
  ofChartTest_apply I x _ _ _ p

/-- Extend a smooth test inside an open chart target by zero on the manifold. -/
def ofOpenChartTest : 𝓓(openChartTarget I x, ℂ) →ₗ[ℂ] ManifoldTestFunction I M where
  toFun := extendOpenChartTest I x
  map_add' g h := by
    apply Subtype.ext
    funext p
    change (extendOpenChartTest I x (g + h) : M → ℂ) p =
      (extendOpenChartTest I x g : M → ℂ) p + (extendOpenChartTest I x h : M → ℂ) p
    simp only [extendOpenChartTest_apply]
    by_cases hp : p ∈ (extChartAt I x).source
    · simp only [indicator_of_mem hp, comp_apply, FunLike.coe_add, Pi.add_apply]
    · simp only [indicator_of_notMem hp, add_zero]
  map_smul' c g := by
    apply Subtype.ext
    funext p
    change (extendOpenChartTest I x (c • g) : M → ℂ) p =
      c • (extendOpenChartTest I x g : M → ℂ) p
    simp only [extendOpenChartTest_apply]
    by_cases hp : p ∈ (extChartAt I x).source
    · simp only [indicator_of_mem hp, comp_apply, FunLike.coe_smul, Pi.smul_apply]
    · simp only [indicator_of_notMem hp, smul_zero]

theorem ofOpenChartTest_apply (g : 𝓓(openChartTarget I x, ℂ)) (p : M) :
    (ofOpenChartTest I x g : M → ℂ) p =
      (extChartAt I x).source.indicator ((g : E → ℂ) ∘ extChartAt I x) p :=
  extendOpenChartTest_apply I x g p

theorem ofOpenChartTest_ofSupportedIn {K : Compacts E}
    (hK : (K : Set E) ⊆ openChartTarget I x) (g : 𝓓_{K}(E, ℂ)) :
    ofOpenChartTest I x (TestFunction.ofSupportedIn hK g) = ofChartTest I x K hK g := by
  apply Subtype.ext
  funext p
  rw [ofOpenChartTest_apply, ofChartTest_apply]
  rfl

private theorem chartDerivativeSup_ofChartTest_le {K : Compacts E}
    (hK : (K : Set E) ⊆ (extChartAt I x).target) (g : 𝓓_{K}(E, ℂ)) (j : ℕ) :
    chartDerivativeSup I x (K : Set E) j (ofChartTest I x K hK g) ≤
      ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K j g := by
  let e := extChartAt I x
  let f := ofChartTest I x K hK g
  have heq : EqOn ((f : M → ℂ) ∘ e.symm) (g : E → ℂ) e.target := by
    intro y hy
    change (f : M → ℂ) (e.symm y) = g y
    rw [ofChartTest_apply, indicator_of_mem (e.map_target hy)]
    exact congrArg (g : E → ℂ) (e.right_inv hy)
  have hnorm (y : E) (hy : y ∈ (K : Set E)) :
      ‖iteratedFDerivWithin ℝ j ((f : M → ℂ) ∘ e.symm) e.target y‖ ≤
        ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K j g := by
    rw [iteratedFDerivWithin_congr heq (hK hy) j,
      iteratedFDerivWithin_of_isOpen j (isOpen_extChartAt_target x) (hK hy)]
    exact norm_iteratedFDeriv_apply_le_seminorm_top ℂ
  change sSup ((fun y ↦ ‖iteratedFDerivWithin ℝ j ((f : M → ℂ) ∘ e.symm) e.target y‖) ''
    (K : Set E)) ≤ ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K j g
  by_cases hn : (K : Set E).Nonempty
  · exact csSup_le (hn.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hnorm y hy)
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.image_empty, Real.sSup_empty]
    exact apply_nonneg _ _

variable [FiniteDimensional ℝ E] [SecondCountableTopology M]
  {D : ManifoldTestFunction I M →ₗ[ℂ] ℂ}

/-- Restriction of a distribution to the tests with support in a fixed compact subset
of a chart is continuous for the fixed-support test topology. -/
def IsDistribution.chartFixedSupportCLM (hD : IsDistribution D) {K : Compacts E}
    (hK : (K : Set E) ⊆ (extChartAt I x).target) : 𝓓_{K}(E, ℂ) →L[ℂ] ℂ := by
  let Q := D.comp (ofChartTest I x K hK)
  refine ⟨Q, ?_⟩
  obtain ⟨N, C, hC, hbound⟩ := hD x (K : Set E) K.isCompact hK
  let p := ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K
  let s := Finset.range (N + 1)
  refine WithSeminorms.continuous_of_isBounded
    (ContDiffMapSupportedIn.withSeminorms ℂ E ℂ ⊤ K) (norm_withSeminorms ℂ ℂ) Q
    (.of_real fun _ ↦ ⟨s, C * (N + 1), fun g ↦ ?_⟩)
  change ‖Q g‖ ≤ C * (N + 1) * s.sup p g
  calc
    ‖Q g‖ ≤ C * ∑ j ∈ s, chartDerivativeSup I x (K : Set E) j (ofChartTest I x K hK g) :=
      hbound _ (tsupport_ofChartTest_subset I x K hK g)
    _ ≤ C * ∑ _j ∈ s, s.sup p g := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) hC
      exact (chartDerivativeSup_ofChartTest_le I x hK g j).trans (Finset.le_sup (f := p) hj g)
    _ = C * (N + 1) * s.sup p g := by
      rw [Finset.sum_const, nsmul_eq_mul]
      simp [s, mul_assoc]

/-- Restrict a manifold distribution by transporting tests from the extended chart
target and extending by zero. The result is a continuous Euclidean test functional. -/
def IsDistribution.chartCLM (hD : IsDistribution D) : 𝓓(openChartTarget I x, ℂ) →L[ℂ] ℂ :=
  TestFunction.mkCLM ℂ (fun g ↦ D (ofOpenChartTest I x g))
    (fun g h ↦ by rw [map_add, map_add]) (fun c g ↦ by rw [map_smul, map_smul])
    (fun K hK ↦ by
      have h := (hD.chartFixedSupportCLM I x hK).continuous
      exact h.congr (fun g ↦ (congrArg D (ofOpenChartTest_ofSupportedIn I x hK g)).symm))

omit [FiniteDimensional ℝ E] [SecondCountableTopology M] in
@[simp] theorem IsDistribution.chartCLM_apply (hD : IsDistribution D)
    (g : 𝓓(openChartTarget I x, ℂ)) :
    hD.chartCLM I x g = D (ofOpenChartTest I x g) := rfl

end Langlands.Analysis.ManifoldTestFunction
