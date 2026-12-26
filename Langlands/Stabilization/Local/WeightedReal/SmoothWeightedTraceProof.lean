import Langlands.Stabilization.Local.WeightedReal.SmoothWeightedTrace
import Langlands.Stabilization.Local.WeightedReal.FiniteWeightedTraceProof
import Langlands.Stabilization.Local.WeightedReal.CompactFiniteTestsProof
import Langlands.Representation.RealReductive.GlobalCharacterProof
import Langlands.Analysis.FrechetClosedGraphLift

/-! # Proof of smooth extension for a closed weight -/

noncomputable section

open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open Langlands.Endoscopy Langlands.Endoscopy.Archimedean Langlands.RealReductive
open Langlands.LinearLieGroup
open Function MeasureTheory Set Filter Topology TopologicalSpace
open scoped CompactlySupported ContDiff Distributions Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Local.WeightedReal

open private continuous_of_frechet_closed_graph from Langlands.Analysis.FrechetClosedGraphLift
open private continuous_trace_on_compactTests
  from Langlands.Representation.RealReductive.GlobalCharacterProof
open private contMDiff_from_realization
  from Langlands.Representation.RealReductive.GlobalCharacterTraceClass

universe u v w z

section Closed

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {D : Submodule ℂ V} {W : D →ₗ[ℂ] V}

omit [CompleteSpace V] in
private theorem graph_iff (W : D →ₗ[ℂ] V) {x y : V} (hx : x ∈ D) :
    (x,y) ∈ range (fun t : D => (t.val, W t)) ↔ y = W ⟨x,hx⟩ := by
  constructor
  · rintro ⟨t, h⟩
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact h₂.symm.trans (congrArg W (Subtype.ext h₁))
  · rintro rfl
    exact ⟨⟨x,hx⟩, rfl⟩

private theorem weight_family {T : Type*} [AddCommGroup T] [Module ℂ T]
    (I : T →ₗ[ℂ] (V →L[ℂ] V)) (hI : ∀ f x, I f x ∈ D) (hW : IsClosedWeight D W) :
    ∃ A : T →ₗ[ℂ] (V →L[ℂ] V), ∀ f x, A f x = W ⟨I f x, hI f x⟩ := by
  let L (f : T) := W.comp ((I f).toLinearMap.codRestrict D (hI f))
  have hc (f : T) : Continuous (L f) := by
    apply LinearMap.continuous_of_isClosed_graph
    have he : ((L f).graph : Set (V × V)) =
        (fun p : V × V => (I f p.1, p.2)) ⁻¹' range (fun t : D => (t.val, W t)) := by
      ext p
      exact (LinearMap.mem_graph_iff _ _).trans (graph_iff W (hI f p.1)).symm
    rw [he]
    exact IsClosed.preimage (((I f).continuous.comp continuous_fst).prodMk continuous_snd) hW
  let B (f : T) : V →L[ℂ] V := ⟨L f, hc f⟩
  have hB (f : T) (x : V) : B f x = W ⟨I f x, hI f x⟩ := rfl
  refine ⟨{ toFun := B, map_add' := ?_, map_smul' := ?_ }, fun _ _ => rfl⟩
  · intro f g
    apply ContinuousLinearMap.ext
    intro x
    rw [add_apply, hB, hB, hB, ← map_add]
    exact congrArg W (Subtype.ext (by simp))
  · intro c f
    apply ContinuousLinearMap.ext
    intro x
    rw [RingHom.id_apply, smul_apply, hB, hB, ← map_smul]
    exact congrArg W (Subtype.ext (by simp))

private theorem weight_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Compacts E) (I A : 𝓓_{K}(E, ℂ) →ₗ[ℂ] (V →L[ℂ] V))
    (hc : Continuous I) (hW : IsClosedWeight D W)
    (hA : ∀ f x, ∃ hx : I f x ∈ D, A f x = W ⟨I f x, hx⟩) :
    Continuous A := by
  let := completeSpace_compactSmoothTests (F := ℂ) K
  let := baireSpace_compactSmoothTests (F := ℂ) K
  let : FirstCountableTopology 𝓓_{K}(E, ℂ) :=
    (ContDiffMapSupportedIn.isUniformEmbedding_pi_structureMapCLM ℝ
      (E := E) (F := ℂ) (n := ⊤) (K := K)).isEmbedding.isInducing.firstCountableTopology
  apply continuous_of_frechet_closed_graph (A.restrictScalars ℝ)
  let P := 𝓓_{K}(E, ℂ) × (V →L[ℂ] V)
  have he : ((A.restrictScalars ℝ).graph : Set P) =
      ⋂ x : V, (fun p : P => (I p.1 x, p.2 x)) ⁻¹' range (fun t : D => (t.val, W t)) := by
    ext p
    rw [SetLike.mem_coe, LinearMap.mem_graph_iff, mem_iInter]
    change p.2 = A p.1 ↔ ∀ x, (I p.1 x, p.2 x) ∈ range (fun t : D => (t.val, W t))
    constructor
    · intro hh x
      obtain ⟨hx, h⟩ := hA p.1 x
      exact (graph_iff W hx).mpr ((congrArg (fun L : V →L[ℂ] V => L x) hh).trans h)
    · intro hh
      apply ContinuousLinearMap.ext
      intro x
      obtain ⟨hx, h⟩ := hA p.1 x
      exact ((graph_iff W hx).mp (hh x)).trans h.symm
  rw [he]
  refine isClosed_iInter fun x => IsClosed.preimage ?_ hW
  exact ((hc.comp continuous_fst).clm_apply continuous_const).prodMk
    (continuous_snd.clm_apply continuous_const)

private def precompose {T : Type*} [AddCommGroup T] [Module ℂ T]
    (A : T →ₗ[ℂ] (V →L[ℂ] V)) (B : V →L[ℂ] V) : T →ₗ[ℂ] (V →L[ℂ] V) where
  toFun f := (A f).comp B
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp

private def trace_map {T : Type*} [AddCommGroup T] [Module ℂ T]
    (A : T →ₗ[ℂ] (V →L[ℂ] V)) (hA : ∀ f, IsTraceClass (A f)) : T →ₗ[ℂ] ℂ where
  toFun f := operatorTrace (A f)
  map_add' f g := by rw [map_add, operatorTrace_add _ _ (hA f) (hA g)]
  map_smul' c f := by rw [map_smul, operatorTrace_smul c _ (hA f), RingHom.id_apply, smul_eq_mul]

end Closed

section Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "Test" => ManifoldTestFunction I G

omit [FiniteDimensional ℝ E] in
private theorem continuous_from_charts {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (m : Test →ₗ[ℂ] Y) (h : ∀ g (L : Compacts E) (hL : (L : Set E) ⊆ (extChartAt I g).target),
      Continuous (m.comp (ManifoldTestFunction.ofChartTest I g L hL))) :
    letI := testTopology E G
    Continuous m := by
  let := testTopology E G
  rw [continuous_iff_le_induced]
  refine sInf_le ⟨?_, isTopologicalAddGroup_induced m, continuousSMul_induced (m.restrictScalars ℝ),
    LocallyConvexSpace.induced (m.restrictScalars ℝ)⟩
  intro g
  rw [continuous_induced_rng]
  change Continuous (m.comp (ManifoldTestFunction.ofOpenChartTest I g))
  apply (TestFunction.continuous_iff_continuous_comp _).mpr
  intro L hL
  apply (h g L hL).congr
  intro f
  exact congrArg m (ManifoldTestFunction.ofOpenChartTest_ofSupportedIn I g hL f).symm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

omit [FiniteDimensional ℝ E] in
private theorem continuous_trace_family (A : Test →ₗ[ℂ] (V →L[ℂ] V))
    (hA : ∀ f, IsTraceClass (A f))
    (hc : ∀ g (L : Compacts E) (hL : (L : Set E) ⊆ (extChartAt I g).target),
      Continuous (A.comp (ManifoldTestFunction.ofChartTest I g L hL))) :
    letI := testTopology E G
    Continuous (trace_map A hA) := by
  apply continuous_from_charts
  intro g L hL
  exact continuous_trace_on_compactTests L
    ⟨A.comp (ManifoldTestFunction.ofChartTest I g L hL), hc g L hL⟩
    (fun _ => hA _)

end Charts

section Integration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (π : G →* (V →L[ℂ] V)) (hπ : IsContinuousRepresentation π)
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

local notation "I" => 𝓘(ℝ, E)
local notation "Test" => ManifoldTestFunction I G

omit [FiniteDimensional ℝ E] [SecondCountableTopology G] in
private theorem continuous_integral_chart (g : G) (L : Compacts E)
    (hL : (L : Set E) ⊆ (extChartAt I g).target) :
    Continuous ((integratedManifoldTestAction I π hπ μ).comp
      (ManifoldTestFunction.ofChartTest I g L hL)) := by
  let e := extChartAt I g
  let S := e.symm '' (L : Set E)
  have hS : IsCompact S := ManifoldTestFunction.isCompact_chartTestSupport I g L hL
  obtain ⟨B, hB, hπB⟩ := exists_nonneg_opNorm_bound_on_compact π hπ hS
  refine (ContDiffMapSupportedIn.withSeminorms ℂ E ℂ ⊤ L)
    |>.continuous_normedSpace_rng (V →L[ℂ] V) _ ?_
  refine ⟨{0}, ⟨μ.real S * B, mul_nonneg ENNReal.toReal_nonneg hB⟩, ?_⟩
  rw [Finset.sup_singleton]
  intro φ
  let q := ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ L 0 φ
  let f := ManifoldTestFunction.ofChartTest I g L hL φ
  let a : C_c(G, ℂ) := ⟨⟨f.val, f.contMDiff.continuous⟩, f.hasCompactSupport⟩
  have ha : tsupport a ⊆ S := ManifoldTestFunction.tsupport_ofChartTest_subset I g L hL φ
  have hIntegral : (∫ x, ‖a x‖ ∂μ) ≤ μ.real S * q := by
    calc
      _ ≤ ∫ x, S.indicator (fun _ => q) x ∂μ := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          ((integrableOn_const hS.measure_ne_top).integrable_indicator hS.measurableSet)
        refine ae_of_all _ fun x => ?_
        change ‖a x‖ ≤ S.indicator (fun _ => q) x
        by_cases hx : x ∈ S
        · obtain ⟨y, hy, rfl⟩ := hx
          rw [indicator_of_mem (mem_image_of_mem e.symm hy)]
          change ‖(ManifoldTestFunction.ofChartTest I g L hL φ : G → ℂ) (e.symm y)‖ ≤ q
          rw [ManifoldTestFunction.ofChartTest_apply, indicator_of_mem (e.map_target (hL hy))]
          exact ContDiffMapSupportedIn.norm_apply_le_seminorm ℂ
        · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun h => hx (ha h)),
            norm_zero]
      _ = _ := by rw [integral_indicator hS.measurableSet, setIntegral_const, smul_eq_mul]
  change ‖integratedCompactSupportAction π hπ μ a‖ ≤ (μ.real S * B) * q
  exact (norm_integratedCompactSupportAction_le π hπ μ a ha hB hπB).trans
    ((mul_le_mul_of_nonneg_right hIntegral hB).trans_eq (mul_right_comm _ _ _))

omit [FiniteDimensional ℝ E] [SecondCountableTopology G] in
private theorem trace_continuity {D : Submodule ℂ V} {W : D →ₗ[ℂ] V}
    (hW : IsClosedWeight D W) (B : V →L[ℂ] V) (A : Test →ₗ[ℂ] (V →L[ℂ] V))
    (he : ∀ f x, ∃ hx : integratedManifoldTestAction I π hπ μ f (B x) ∈ D,
      A f x = W ⟨integratedManifoldTestAction I π hπ μ f (B x), hx⟩)
    (ht : ∀ f, IsTraceClass (A f)) :
    letI := testTopology E G
    Continuous A ∧ Continuous (trace_map A ht) := by
  have hc (g : G) (L : Compacts E) (hL : (L : Set E) ⊆ (extChartAt I g).target) :
      Continuous (A.comp (ManifoldTestFunction.ofChartTest I g L hL)) := by
    let M := (integratedManifoldTestAction I π hπ μ).comp
      (ManifoldTestFunction.ofChartTest I g L hL)
    apply weight_continuous L (precompose (T := 𝓓_{L}(E, ℂ)) (V := V) M B) _
      _ hW (fun _ x => he _ x)
    exact (continuous_integral_chart π hπ μ g L hL).clm_comp continuous_const
  exact ⟨continuous_from_charts A hc, continuous_trace_family A ht hc⟩

end Integration

section Factorization

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

set_option maxHeartbeats 600000 in
private theorem trace_class_weight (R : RealReductiveGroup 𝔸 G)
    (π : HilbertRepresentation G) (μ : Measure G) [μ.IsHaarMeasure]
    {C : ℝ} (hC : HasKTypeMultiplicityBound R π C)
    (D : Submodule ℂ π.Space) (W : D →ₗ[ℂ] π.Space)
    (A : GlobalTestFunction R →ₗ[ℂ] (π.Space →L[ℂ] π.Space))
    (hA : ∀ f x, ∃ hx : integratedCompactSupportAction π.action π.continuous_action μ
        (globalTestWeight R f) x ∈ D,
      A f x = W ⟨integratedCompactSupportAction π.action π.continuous_action μ
        (globalTestWeight R f) x, hx⟩)
    (f : GlobalTestFunction R) : IsTraceClass (A f) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := moduleNormedRing_completeSpace 𝔸
  let := R.expChartedSpace
  let := R.lieGroup ∞
  let : T2Space G := R.isEmbedding.t2Space
  let := R.secondCountableTopology
  let := R.locallyCompactSpace
  have hreal : IsClosedLinearRealization 𝓘(ℝ, R.lieAlgebra) R.toUnits :=
    ⟨R.isClosedEmbedding, Bridge.contMDiff_coe_toUnits R, fun _ hp =>
      contMDiff_from_realization R hp.contMDiff⟩
  have hf : f.val ∈ smoothCompactKernels R.lieAlgebra G := f.property
  obtain ⟨n, φ, ψ, _, hfac⟩ :=
    exists_eq_sum_gardingKernelConvolution hreal μ (U := univ) univ_mem ⟨f.val, hf⟩
  let w (a : smoothCompactKernels R.lieAlgebra G) : GlobalTestFunction R :=
    ⟨a.val, a.property⟩
  let T := (integratedCompactSupportAction π.action π.continuous_action μ).comp (globalTestWeight R)
  have hsum : f = ∑ i, w (gardingKernelConvolution μ (φ i) (ψ i)) := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, w] using congrArg Subtype.val hfac
  rw [hsum, map_sum]
  refine Finset.induction_on Finset.univ (by simpa using isTraceClass_zero) ?_
  intro i s hi hs
  rw [Finset.sum_insert hi]
  refine isTraceClass_add _ _ ?_ hs
  let a := w (gardingKernelConvolution μ (φ i) (ψ i))
  have hconv : T a = (T (w (φ i))).comp (T (w (ψ i))) :=
    integratedCompactSupportAction_convolution π.action π.continuous_action μ
      (globalTestWeight R (w (φ i))) (globalTestWeight R (w (ψ i)))
      (globalTestWeight R a) (fun _ => rfl)
  have hw : A a = (A (w (φ i))).comp (T (w (ψ i))) := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨_, h₁⟩ := hA a x
    obtain ⟨_, h₂⟩ := hA (w (φ i)) (T (w (ψ i)) x)
    rw [ContinuousLinearMap.comp_apply, h₁, h₂]
    exact congrArg W (Subtype.ext (congrArg (fun L : π.Space →L[ℂ] π.Space => L x) hconv))
  change IsTraceClass (A a)
  rw [hw]
  exact isTraceClass_postcomp _ _ (isTraceClass_integrated_globalTest R π hC μ (w (ψ i)))

end Factorization

private theorem dense_left_finite (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [IsTopologicalGroup G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] (K : Subgroup G) [CompactSpace K] :
    letI := testTopology E G
    Dense (compactFiniteTests E (fun (k : K) (g : G) => (k : G)⁻¹ * g) :
      Set (ManifoldTestFunction 𝓘(ℝ, E) G)) := by
  have : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  let r := fun (k : K) (g : G) => (k : G)⁻¹ * g
  have h := compactFiniteTests_density E G E G K r K.subtype (fun p => p.2⁻¹ * p.1)
    continuous_subtype_val (((contMDiff_inv 𝓘(ℝ, E) ∞).comp contMDiff_snd).mul contMDiff_fst)
    (fun _ _ => rfl) (by simp [r]) (by simp [r, mul_assoc])
  exact h.2.1

private theorem finite_comparison {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V]
    {F D : Submodule ℂ V} (hF : F ≤ D) (W : D →ₗ[ℂ] V) {U A : V →L[ℂ] V}
    (he : ∀ x, ∃ hx : U x ∈ D, A x = W ⟨U x, hx⟩)
    {c : ℂ} (hc : HasFiniteWeightedTrace F (W.comp (Submodule.inclusion hF)) U c) :
    HasFiniteWeightedTrace F (W.comp (Submodule.inclusion hF)) U (operatorTrace A) := by
  obtain ⟨L, hd, ht, _, hl⟩ := hc
  have heq : L = A := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨_, hx⟩ := hl x
    obtain ⟨_, hy⟩ := he x
    exact hx.trans hy.symm
  exact ⟨L, hd, ht, congrArg operatorTrace heq, hl⟩

set_option maxHeartbeats 800000 in
theorem smoothWeightedTrace
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (X : Type w) :
    SmoothWeightedTraceStatement.{u,v,w,z} 𝔸 G X := by
  intro R B χ π δ μ _
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  let := R.lieGroup ∞
  let : T2Space G := R.isEmbedding.t2Space
  let := R.secondCountableTopology
  let := testTopology R.lieAlgebra G
  intro K F I T hadm hmul D W hF hs hW
  obtain ⟨C, hC⟩ := hmul
  have hI (f : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G) (x : π.ordinary.Space) :
      I f x ∈ D :=
    hs (isSmoothVector_integratedManifoldTestAction 𝓘(ℝ, R.lieAlgebra) π.ordinary.action
      π.ordinary.continuous_action μ f x)
  obtain ⟨L, hL⟩ := weight_family (V := π.ordinary.Space)
    (T := ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G) I hI hW
  have htL (f : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G) : IsTraceClass (L f) :=
    trace_class_weight R π.ordinary μ hC D W L (fun g x => ⟨hI g x, hL g x⟩) f
  let A := precompose (T := ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G)
    (V := π.ordinary.Space) L (π.op δ)
  have ht (f) : IsTraceClass (A f) := isTraceClass_precomp _ _ (htL f)
  have he (f x) : ∃ hx : I f (π.op δ x) ∈ D, A f x = W ⟨I f (π.op δ x), hx⟩ :=
    ⟨hI f _, hL f _⟩
  have hc := trace_continuity (E := ↥R.lieAlgebra) (V := π.ordinary.Space) π.ordinary.action
    π.ordinary.continuous_action μ hW (π.op δ) A he ht
  refine ⟨A, trace_map A ht, hc.1, hc.2, he, fun f => ⟨ht f, rfl⟩, ?_, ?_⟩
  · intro f
    obtain ⟨_, ⟨hj, -⟩, -⟩ := (finiteWeightedTrace R.lieAlgebra G X B χ π δ μ K hadm).2
      (W.comp (Submodule.inclusion hF))
    exact finite_comparison hF W (A := A f.val) (he f.val) (hj f)
  · intro J' hJ' h
    apply DFunLike.coe_injective
    exact Continuous.ext_on (dense_left_finite R.lieAlgebra R.maximalCompact) hJ' hc.2
      (fun f hf => h ⟨f, hf⟩)

end Langlands.Stabilization.Local.WeightedReal
