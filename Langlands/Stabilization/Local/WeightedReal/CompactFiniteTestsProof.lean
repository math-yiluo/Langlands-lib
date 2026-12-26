import Langlands.Stabilization.Local.WeightedReal.CompactFiniteTests
import Langlands.Stabilization.Local.WeightedReal.CutoffExtensionProof
import Langlands.Analysis.BoundarylessManifoldWeightedIntegral
import Langlands.Analysis.CompactHeightAverage
import Langlands.Analysis.DistributionFamilyIntegral
import Langlands.Analysis.FixedSupportTestFamily
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import Mathlib.Analysis.LocallyConvex.Separation

/-! # Compact-finite approximation by weighted averages -/

noncomputable section

open Langlands.Analysis Langlands.CompactRepresentativeWeights Langlands.FiniteVectors
open Filter Function Set TopologicalSpace MeasureTheory
open scoped ContDiff Distributions Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Local.WeightedReal

section Charts

variable {K E P : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ E] in
/-- A local representation by smooth kernels with continuous parameter maps
suffices to control all derivatives in the test variable. -/
private theorem family_of_local (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ : K → E → ℂ}
    (h : ∀ q : K × E, ∃ (b : K → P) (G : P × E → ℂ), ContinuousAt b q.1 ∧ ContDiff ℝ ∞ G ∧
      ∀ᶠ z in 𝓝 q, Φ z.1 z.2 = G (b z.1, z.2)) : SmoothCompactFamily Φ := by
  refine ⟨fun k => contDiff_iff_contDiffAt.mpr (fun x => ?_), fun i => ?_,
    ⟨univ, isCompact_univ, fun k hk => False.elim (hk (mem_univ k))⟩⟩
  · obtain ⟨b, G, _, hG, he⟩ := h (k,x)
    have hc : ContDiff ℝ ∞ (fun y => G (b k, y)) := hG.comp (contDiff_const.prodMk contDiff_id)
    exact hc.contDiffAt.congr_of_eventuallyEq
      (((continuous_const (y := k)).prodMk continuous_id).continuousAt.eventually he)
  · refine continuous_iff_continuousAt.mpr fun q => ?_
    obtain ⟨b, G, hb, hG, he⟩ := h q
    have hc := (continuous_iteratedFDeriv_snd hG i).continuousAt.comp
      ((hb.comp (x := q) continuousAt_fst).prodMk continuousAt_snd)
    apply hc.congr
    filter_upwards [eventually_eventually_nhds.mpr he] with z hz
    have hslice : Φ z.1 =ᶠ[𝓝 z.2] (fun y => G (b z.1, y)) :=
      ((continuous_const (y := z.1)).prodMk continuous_id).continuousAt.eventually hz
    exact (hslice.iteratedFDeriv (𝕜 := ℝ) i).eq_of_nhds.symm

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace P N] [IsManifold 𝓘(ℝ, P) ∞ N]

private theorem chart_family (x : M) (w : E → ℂ) (hw : ContDiff ℝ ∞ w)
    (hs : tsupport w ⊆ (extChartAt 𝓘(ℝ, E) x).target) (j : K → N) (hj : Continuous j)
    (F : M × N → ℂ) (hF : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, P)) 𝓘(ℝ, ℂ) ∞ F) (c : C(K, ℂ)) :
    SmoothCompactFamily (fun k y => c k * (w y * F ((extChartAt 𝓘(ℝ, E) x).symm y, j k))) := by
  let e := extChartAt 𝓘(ℝ, E) x
  apply family_of_local (ℂ × P)
  intro q
  by_cases hy : q.2 ∈ tsupport w
  · let n := j q.1
    let d := extChartAt 𝓘(ℝ, P) n
    let b (k : K) : ℂ × P := (c k, d (j k))
    have hjn : j q.1 ∈ d.source := mem_extChartAt_source n
    have hb : ContinuousAt b q.1 := c.continuous.continuousAt.prodMk
      (((continuousOn_extChartAt (I := 𝓘(ℝ, P)) n).continuousAt
        ((isOpen_extChartAt_source n).mem_nhds hjn)).comp hj.continuousAt)
    let U : Set ((ℂ × P) × E) := {p | p.1.2 ∈ d.target} ∩ {p | p.2 ∈ e.target}
    have hU : IsOpen U := ((isOpen_extChartAt_target n).preimage
      (continuous_snd.comp continuous_fst)).inter ((isOpen_extChartAt_target x).preimage continuous_snd)
    let V (p : (ℂ × P) × E) := p.1.1 * (w p.2 * F (e.symm p.2, d.symm p.1.2))
    have hV : ContDiffOn ℝ ∞ V U := by
      have h1 : ContMDiffOn 𝓘(ℝ, (ℂ × P) × E) 𝓘(ℝ, E) ∞ Prod.snd U :=
        contDiff_snd.contMDiff.contMDiffOn
      have h2 : ContMDiffOn 𝓘(ℝ, (ℂ × P) × E) 𝓘(ℝ, P) ∞ (fun p => p.1.2) U :=
        (contDiff_snd.comp contDiff_fst).contMDiff.contMDiffOn
      have hm := (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) x).comp h1 (fun _ h => h.2)
      have hn := (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, P)) n).comp h2 (fun _ h => h.1)
      exact (contDiff_fst.comp contDiff_fst).contDiffOn.mul
        ((hw.comp contDiff_snd).contDiffOn.mul (hF.comp_contMDiffOn (hm.prodMk hn)).contDiffOn)
    obtain ⟨L, hL, hq, hLU⟩ := exists_compact_subset (x := (b q.1,q.2)) hU
      ⟨d.map_source hjn, hs hy⟩
    obtain ⟨a, -, ha, -, hav⟩ := exists_contDiff_cutoff_smul hU hL hLU hV
    refine ⟨b, _, hb, hav, ?_⟩
    have ht : ContinuousAt (fun z : K × E => (b z.1, z.2)) q :=
      (hb.comp continuousAt_fst).prodMk continuousAt_snd
    filter_upwards [ht (isOpen_interior.mem_nhds hq),
      (hj.comp continuous_fst).continuousAt ( (isOpen_extChartAt_source n).mem_nhds hjn)] with z hz hzn
    have haz : a (b z.1, z.2) = 1 := ha (interior_subset hz)
    change j z.1 ∈ d.source at hzn
    simp only [haz, one_smul, V, b, e, d.left_inv hzn]
  · refine ⟨fun _ => 0, fun _ => 0, continuousAt_const, contDiff_const, ?_⟩
    filter_upwards [continuousAt_snd (p := q) ((isClosed_tsupport (f := w)).isOpen_compl.mem_nhds hy)] with z hz
    rw [show w z.2 = 0 from image_eq_zero_of_notMem_tsupport hz, zero_mul, mul_zero]

variable [T2Space M] [T2Space K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

local notation "Test" => ManifoldTestFunction 𝓘(ℝ, E) M

private def testProd (u f : Test) : Test :=
  ⟨fun y => u.val y * f.val y, (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
    (u.contMDiff.prodMk_space f.contMDiff), u.hasCompactSupport.mul_right⟩

omit [FiniteDimensional ℝ E] in
private theorem lift_product (x : M) (L : Compacts E)
    (hL : (L : Set E) ⊆ ManifoldTestFunction.openChartTarget 𝓘(ℝ, E) x)
    (w v : 𝓓_{L}(E, ℂ)) (u g : Test)
    (hu : ManifoldTestFunction.ofChartTest 𝓘(ℝ, E) x L hL w = u)
    (hv : ∀ y, v y = w y * g.val ((extChartAt 𝓘(ℝ, E) x).symm y)) :
    ManifoldTestFunction.ofOpenChartTest 𝓘(ℝ, E) x (TestFunction.ofSupportedIn hL v) =
      testProd u g := by
  rw [← hu, ManifoldTestFunction.ofOpenChartTest_ofSupportedIn]
  apply Subtype.ext
  funext y
  simp only [testProd, ManifoldTestFunction.ofChartTest_apply]
  by_cases hy : y ∈ (extChartAt 𝓘(ℝ, E) x).source
  · simp only [indicator_of_mem hy, comp_apply, hv, (extChartAt 𝓘(ℝ, E) x).left_inv hy]
  · simp only [indicator_of_notMem hy, zero_mul]

set_option maxHeartbeats 600000 in
private theorem chart_weak (x : M) (u : Test)
    (hu : tsupport u.val ⊆ (extChartAt 𝓘(ℝ, E) x).source)
    (j : K → N) (hj : Continuous j)
    (F : M × N → ℂ) (hF : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, P)) 𝓘(ℝ, ℂ) ∞ F)
    (μ : Measure K) [IsFiniteMeasure μ] (c : C(K, ℂ))
    (g : K → Test) (hg : ∀ k y, (g k).val y = F (y, j k))
    (h : Test) (hh : ∀ y, h.val y = ∫ k, c k * (g k).val y ∂μ)
    (ℓ : Test →ₗ[ℂ] ℂ) (hℓ : letI := testTopology E M; Continuous ℓ) :
    Continuous (fun k => ℓ (testProd u (g k))) ∧
    ℓ (testProd u h) = ∫ k, c k * ℓ (testProd u (g k)) ∂μ := by
  let := testTopology E M
  let e := extChartAt 𝓘(ℝ, E) x
  let Ω := ManifoldTestFunction.openChartTarget 𝓘(ℝ, E) x
  let L : Compacts E := ⟨e '' tsupport u.val,
    u.hasCompactSupport.isCompact.image_of_continuousOn ((continuousOn_extChartAt x).mono hu)⟩
  have hL : (L : Set E) ⊆ Ω := image_subset_iff.mpr fun _ hy => e.map_source (hu hy)
  have hback : tsupport u.val ⊆ e.symm '' (L : Set E) := fun y hy =>
    ⟨e y, mem_image_of_mem e hy, e.left_inv (hu hy)⟩
  let w := ManifoldTestFunction.toChartTest 𝓘(ℝ, E) x L hL u hback
  have hw : ManifoldTestFunction.ofChartTest 𝓘(ℝ, E) x L hL w = u :=
    ManifoldTestFunction.ofChartTest_toChartTest 𝓘(ℝ, E) x L hL u hback
  let T : 𝓓(Ω, ℂ) →L[ℂ] ℂ := ⟨ℓ.comp (ManifoldTestFunction.ofOpenChartTest 𝓘(ℝ, E) x),
    hℓ.comp (continuous_extend_chart E x)⟩
  let Φ (k : K) (y : E) := w y * (g k).val (e.symm y)
  have hΦ (a : C(K, ℂ)) : SmoothCompactFamily (fun k y => a k * Φ k y) := by
    simp only [Φ, hg]
    exact chart_family x w w.contDiff (w.tsupport_subset.trans hL) j hj F hF a
  have hΦ₁ : SmoothCompactFamily Φ := by simpa using hΦ 1
  have hΦ0 (k : K) (y : E) (hy : y ∉ L) : Φ k y = 0 := by
    simp only [Φ, show w y = 0 from w.zero_on_compl hy, zero_mul]
  let φ (k : K) : 𝓓_{L}(E, ℂ) := ContDiffMapSupportedIn.of_support_subset (hΦ₁.contDiff k)
    (fun y hy => by by_contra h'; exact hy (hΦ0 k y h'))
  have hφ (k : K) : T (TestFunction.ofSupportedIn hL (φ k)) = ℓ (testProd u (g k)) :=
    congrArg ℓ (lift_product x L hL w (φ k) u (g k) hw (fun _ => rfl))
  constructor
  · have hc : Continuous φ := ContDiffMapSupportedIn.continuous_iff_comp φ |>.mpr
      (fun i => continuous_structureMapCLM_family hΦ₁ φ (fun _ _ => rfl) i)
    simp_rw [← hφ]
    exact T.continuous.comp ((TestFunction.continuous_ofSupportedIn hL).comp hc)
  · let ψ : 𝓓_{L}(E, ℂ) := ContDiffMapSupportedIn.of_support_subset
      (contDiff_integral_family (μ := μ) (hΦ c)) (fun y hy => by
        by_contra hn
        exact hy (by simp [hΦ0 _ y hn]))
    have hψ : ∀ y, ψ y = w y * h.val (e.symm y) := by
      intro y
      change (∫ k, c k * Φ k y ∂μ) = _
      rw [hh, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun k => mul_left_comm _ _ _)
    have hψ' : T (TestFunction.ofSupportedIn hL ψ) = ℓ (testProd u h) :=
      congrArg ℓ (lift_product x L hL w ψ u h hw hψ)
    rw [← hψ', map_integral_family (μ := μ) T (hΦ c) hL
      (fun k y hy => by rw [hΦ0 k y hy, mul_zero])
      (fun k => c k • TestFunction.ofSupportedIn hL (φ k)) (fun _ _ => rfl) _ (fun _ => rfl)]
    simp_rw [map_smul, smul_eq_mul, hφ]

variable [SecondCountableTopology M]

/-- Partition one fixed cutoff of the common support into finitely many chart pieces. -/
private theorem weak_average (j : K → N) (hj : Continuous j)
    (F : M × N → ℂ) (hF : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, P)) 𝓘(ℝ, ℂ) ∞ F)
    (μ : Measure K) [IsFiniteMeasure μ] (c : C(K, ℂ))
    (g : K → Test) (hg : ∀ k y, (g k).val y = F (y, j k))
    (h : Test) (hh : ∀ y, h.val y = ∫ k, c k * (g k).val y ∂μ)
    {S : Set M} (hS : IsCompact S) (hgs : ∀ k, tsupport (g k).val ⊆ S) (hhs : tsupport h.val ⊆ S)
    (ℓ : Test →ₗ[ℂ] ℂ) (hℓ : letI := testTopology E M; Continuous ℓ) :
    Continuous (fun k => ℓ (g k)) ∧ ℓ h = ∫ k, c k * ℓ (g k) ∂μ := by
  classical
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨u, hu⟩ := exists_height_cutoff_on E hS
  let V (x : M) := (extChartAt 𝓘(ℝ, E) x).source
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E)
    hS.isClosed V (fun x => isOpen_extChartAt_source x)
    (fun y _ => mem_iUnion.mpr ⟨y, mem_extChartAt_source y⟩)
  let t (i : M) : Test :=
    ⟨fun y => u.val y * (ρ i y : ℂ),
      (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
        (u.contMDiff.prodMk_space (Complex.ofRealCLM.contDiff.contMDiff.comp (ρ i).contMDiff)),
      u.hasCompactSupport.mul_right⟩
  have ht (i : M) : tsupport (t i).val ⊆ V i :=
    tsupport_mul_subset_right.trans ((tsupport_comp_subset Complex.ofReal_zero (ρ i)).trans (hρ i))
  have hf := ρ.locallyFinite.finite_nonempty_inter_compact hS
  let J := hf.toFinset
  have hsum (v : Test) (hv : tsupport v.val ⊆ S) : ℓ v = ∑ i ∈ J, ℓ (testProd (t i) v) := by
    rw [← map_sum]
    apply congrArg ℓ
    apply Subtype.ext
    funext y
    simp only [Submodule.coe_sum, Finset.sum_apply]
    change v.val y = ∑ i ∈ J, u.val y * (ρ i y : ℂ) * v.val y
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    by_cases hy : y ∈ S
    · have hJ : ρ.finsupport y ⊆ J := fun i hi =>
        hf.mem_toFinset.mpr ⟨y, (ρ.mem_finsupport y).mp hi, hy⟩
      rw [hu y hy, ← Complex.ofReal_sum, ρ.sum_finsupport' y hy hJ, Complex.ofReal_one,
        one_mul, one_mul]
    · rw [show v.val y = 0 from image_eq_zero_of_notMem_tsupport (fun h => hy (hv h)), mul_zero]
  have hw (i : M) := chart_weak i (t i) (ht i) j hj F hF μ c g hg h hh ℓ hℓ
  have hg' (k : K) := hsum (g k) (hgs k)
  simp_rw [hg', hsum h hhs]
  refine ⟨continuous_finsetSum J (fun i _ => (hw i).1), ?_⟩
  simp_rw [Finset.mul_sum]
  have hi (i : M) : Integrable (fun k => c k * ℓ (testProd (t i) (g k))) μ :=
    (c.continuous.mul (hw i).1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum J (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => (hw i).2

end Charts

section Scalar

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (M : Type*) [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "Test" => ManifoldTestFunction 𝓘(ℝ, E) M

private theorem continuous_complex_const (c : ℂ) :
    letI := testTopology E M
    Continuous (fun f : Test => c • f) := by
  let := testTopology E M
  have := testTopology_addGroup E (X := M)
  have := testTopology_smul E (X := M)
  have := testTopology_locallyConvex E (X := M)
  let m : Module.End ℂ Test := c • LinearMap.id
  change Continuous m
  rw [continuous_iff_le_induced]
  refine sInf_le ⟨?_, isTopologicalAddGroup_induced m, continuousSMul_induced (m.restrictScalars ℝ),
    LocallyConvexSpace.induced (m.restrictScalars ℝ)⟩
  intro x
  rw [continuous_induced_rng]
  let i := ManifoldTestFunction.ofOpenChartTest 𝓘(ℝ, E) x
  change Continuous (m.comp i)
  apply (TestFunction.continuous_iff_continuous_comp _).mpr
  intro L hL
  have he : m.comp i ∘ (TestFunction.ofSupportedIn hL : 𝓓_{L}(E, ℂ) → _) =
      i ∘ TestFunction.ofSupportedIn hL ∘ (fun f : 𝓓_{L}(E, ℂ) => c • f) := by
    funext f
    change c • i (TestFunction.ofSupportedIn hL f) = i (TestFunction.ofSupportedIn hL (c • f))
    rw [← map_smul]
    rfl
  rw [he]
  have hc : Continuous (fun f : 𝓓_{L}(E, ℂ) => c • f) := continuous_id.const_smul c
  exact (continuous_extend_chart E x).comp ((TestFunction.continuous_ofSupportedIn hL).comp hc)

private theorem continuous_complex_smul :
    @ContinuousSMul ℂ Test _ _ (testTopology E M) := by
  let := testTopology E M
  have := testTopology_addGroup E (X := M)
  have := testTopology_smul E (X := M)
  constructor
  have he : (fun p : ℂ × Test => p.1 • p.2) =
      fun p => p.1.re • p.2 + p.1.im • (Complex.I • p.2) := by
    funext p
    apply Subtype.ext
    funext y
    change p.1 • p.2.val y = p.1.re • p.2.val y + p.1.im • (Complex.I • p.2.val y)
    simp only [Complex.real_smul, smul_eq_mul]
    rw [← mul_assoc, ← add_mul, Complex.re_add_im]
  rw [he]
  exact ((Complex.continuous_re.comp continuous_fst).smul continuous_snd).add
    ((Complex.continuous_im.comp continuous_fst).smul
      ((continuous_complex_const E M Complex.I).comp continuous_snd))

end Scalar

section Approximation

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [T2Space K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {N : Type*} [TopologicalSpace N] [ChartedSpace P N] [IsManifold 𝓘(ℝ, P) ∞ N]

local notation "Test" => ManifoldTestFunction 𝓘(ℝ, E) M

omit [SecondCountableTopology M] [FiniteDimensional ℝ E] [SecondCountableTopology K] in
private theorem closure_of_weak_average
    (μ : Measure K) [IsFiniteMeasure μ] [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    (g : K → Test) (A : C(K, ℂ) →ₗ[ℂ] Test)
    (hA : ∀ (ℓ : Test →ₗ[ℂ] ℂ), (letI := testTopology E M; Continuous ℓ) →
      ∀ c : C(K, ℂ), Continuous (fun k => ℓ (g k)) ∧
        ℓ (A c) = ∫ k, c k * ℓ (g k) ∂μ) :
    letI := testTopology E M
    g 1 ∈ closure (A '' {c : C(K, ℂ) | c ∈ finiteWeights}) := by
  let := testTopology E M
  have := testTopology_addGroup E (X := M)
  have := testTopology_smul E (X := M)
  have := testTopology_locallyConvex E (X := M)
  have := continuous_complex_smul E M
  let W := (finiteWeights (K := K)).toSubalgebra.toSubmodule.map A
  let S := W.topologicalClosure
  change g 1 ∈ S
  by_contra hn
  obtain ⟨L, b, hb, hg⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    (S.restrictScalars ℝ).convex W.isClosed_topologicalClosure hn
  have hz (z : Test) (hz : z ∈ S) : L z = 0 := by
    by_contra h
    have h' := hb ((((b + 1 : ℝ) : ℂ) / L z) • z) (S.smul_mem _ hz)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h] at h'
    change b + 1 < b at h'
    linarith
  let u : C(K, ℂ) := ⟨fun k => L (g k), (hA L.toLinearMap L.continuous 0).1⟩
  have hu : u = 0 := by
    apply CompactHeightAverage.eq_of_finiteWeights μ
    intro c hc
    have h := (hA L.toLinearMap L.continuous c).2
    change L (A c) = ∫ k, c k * u k ∂μ at h
    rw [← h, hz _ (W.le_topologicalClosure ⟨c, hc, rfl⟩)]
    simp
  have h1 : L (g 1) = 0 := congrArg (fun v : C(K, ℂ) => v 1) hu
  rw [h1] at hg
  have h0 := hb 0 S.zero_mem
  rw [map_zero] at h0
  exact lt_asymm h0 hg

private theorem approx_orbit
    (μ : Measure K) [IsFiniteMeasure μ] [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    (r : K → M → M) (j : K → N) (a : M × N → M) (hj : Continuous j)
    (ha : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, P)) 𝓘(ℝ, E) ∞ a)
    (har : ∀ k x, a (x, j k) = r k x) (hone : ∀ x, r 1 x = x)
    (hmul : ∀ k l x, r l (r k x) = r (k * l) x) (f : Test) :
    letI := testTopology E M
    IsCompact (image2 r univ (tsupport f.val)) ∧
      f ∈ closure {g ∈ compactFiniteTests E r | tsupport g.val ⊆ image2 r univ (tsupport f.val)} := by
  let := testTopology E M
  let S := image2 r univ (tsupport f.val)
  have hS : IsCompact S := by
    have hr : Continuous (fun p : K × M => r p.1 p.2) := by
      simp_rw [← har]
      exact ha.continuous.comp (continuous_snd.prodMk (hj.comp continuous_fst))
    rw [show S = _ from (Set.image_prod r).symm]
    exact (isCompact_univ.prod f.hasCompactSupport).image hr
  refine ⟨hS, ?_⟩
  let F (z : M × N) := f.val (a z)
  have hF : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, P)) 𝓘(ℝ, ℂ) ∞ F := f.contMDiff.comp ha
  have hs (k : K) : tsupport (fun x => f.val (r k x)) ⊆ S := by
    refine closure_minimal (fun x hx => ?_) hS.isClosed
    exact ⟨k⁻¹, mem_univ _, r k x, subset_closure hx, by rw [hmul, mul_inv_cancel, hone]⟩
  let g (k : K) : Test :=
    ⟨fun x => f.val (r k x), by
      simp_rw [← har]
      exact hF.comp (contMDiff_id.prodMk contMDiff_const),
      hS.of_isClosed_subset (isClosed_tsupport _) (hs k)⟩
  have hg (k : K) (x : M) : (g k).val x = F (x, j k) := congrArg f.val (har k x).symm
  let avg (c : C(K, ℂ)) (x : M) := ∫ k, c k * (g k).val x ∂μ
  have hs' (c : C(K, ℂ)) : tsupport (avg c) ⊆ S := by
    refine closure_minimal (fun x hx => ?_) hS.isClosed
    by_contra h
    have he (k : K) : (g k).val x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h' => h (hs k h'))
    exact hx (by simp [avg, he])
  have hi (x : M) (c : C(K, ℂ)) : Integrable (fun k => c k * (g k).val x) μ := by
    simp_rw [hg]
    exact (c.continuous.mul (hF.continuous.comp (continuous_const.prodMk hj))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let A : C(K, ℂ) →ₗ[ℂ] Test :=
    { toFun := fun c => ⟨avg c, by
        have h := contMDiff_boundarylessWeightedIntegral 𝓘(ℝ, P) μ c ⟨j, hj⟩ 𝓘(ℝ, E) F hF
        simpa only [avg, hg, smul_eq_mul, mul_comm] using! h,
        hS.of_isClosed_subset (isClosed_tsupport _) (hs' c)⟩
      map_add' := by
        intro c d
        apply Subtype.ext
        funext x
        change avg (c + d) x = avg c x + avg d x
        simp only [avg, ContinuousMap.add_apply, add_mul, integral_add (hi x c) (hi x d)]
      map_smul' := by
        intro z c
        apply Subtype.ext
        funext x
        change avg (z • c) x = z • avg c x
        simp only [avg, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul] }
  have hv := closure_of_weak_average μ g A (fun ℓ hℓ c =>
    weak_average j hj F hF μ c g hg (A c) (fun _ => rfl) hS hs (hs' c) ℓ hℓ)
  rw [show g 1 = f from Subtype.ext (funext fun x => congrArg f.val (hone x))] at hv
  refine closure_mono ?_ hv
  rintro _ ⟨c, hc, rfl⟩
  let B := (manifoldTestFunctions 𝓘(ℝ, E) M).subtype.comp A
  have hfg : (orbitSpan leftRegular c).FG := (Submodule.fg_iff_finiteDimensional _).mpr hc
  refine ⟨⟨_, hfg.map B, fun k => ⟨leftRegular k c, action_mem_orbitSpan leftRegular k c, ?_⟩⟩,
    hs' c⟩
  funext x
  change avg (leftRegular k c) x = avg c (r k x)
  unfold avg
  rw [← integral_mul_left_eq_self (μ := μ) (fun l => leftRegular k c l * (g l).val x) k]
  simp only [g, leftRegular_apply, inv_mul_cancel_left, hmul]

end Approximation

private theorem extend_dense {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] (S : Submodule ℂ V) (hS : Dense (S : Set V))
    (ℓ : S →ₗ[ℂ] ℂ) (hℓ : Continuous ℓ) :
    ∃! L : V →ₗ[ℂ] ℂ, Continuous L ∧ ∀ z : S, L z.val = ℓ z := by
  let _ : UniformSpace V := IsTopologicalAddGroup.rightUniformSpace V
  have : IsUniformAddGroup V := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup S := .comap S.subtype
  let l : S →L[ℂ] ℂ := ⟨ℓ, hℓ⟩
  let i : S →L[ℂ] V := ⟨S.subtype, continuous_subtype_val⟩
  have hd : DenseRange i := by
    change Dense (range (Subtype.val : S → V))
    rw [Subtype.range_coe]
    exact hS
  have hi : IsUniformInducing i := isUniformEmbedding_subtype_val.isUniformInducing
  exact ⟨(l.extend i).toLinearMap, ⟨(l.extend i).continuous, l.extend_eq hd hi⟩,
    fun L hL => congrArg ContinuousLinearMap.toLinearMap
      (l.extend_unique hd hi ⟨L, hL.1⟩ (ContinuousLinearMap.ext hL.2)).symm⟩

/-- Compact-finite tests approximate on the compact saturation of each support. -/
theorem compactFiniteTests_density
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (N : Type*) [TopologicalSpace N] [ChartedSpace P N] [IsManifold 𝓘(ℝ, P) ∞ N]
    (K : Type*) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [T2Space K] [SecondCountableTopology K] :
    CompactFiniteTestsStatement E M P N K := by
  let := testTopology E M
  have := testTopology_addGroup E (X := M)
  have := continuous_complex_smul E M
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  intro r j a hj ha har hone hmul
  have hv := approx_orbit (Measure.haar (G := K)) r j a hj ha har hone hmul
  have hd : Dense (compactFiniteTests E r : Set (ManifoldTestFunction 𝓘(ℝ, E) M)) :=
    fun f => closure_mono (fun _ h => h.1) (hv f).2
  exact ⟨hv, hd, extend_dense _ hd⟩

end Langlands.Stabilization.Local.WeightedReal
