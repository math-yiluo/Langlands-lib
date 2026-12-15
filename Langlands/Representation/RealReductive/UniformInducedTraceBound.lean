import Langlands.Analysis.OperatorTraceProof
import Langlands.Analysis.SeveralComplex.ParametricIntegral
import Langlands.Representation.RealReductive.GlobalCharacterTraceClass
import Langlands.Analysis.SeveralComplex.CartanCube.Holomorphy
import Mathlib.Topology.UniformSpace.Ascoli

/-! # Uniform bounds on finite diagonal sums of integrated actions -/

noncomputable section

open Function MeasureTheory Set Filter Topology Metric
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open Langlands.LinearLieGroup Langlands.Analysis.SeveralComplex
open scoped CompactlySupported ContDiff Manifold InnerProductSpace Pointwise

set_option autoImplicit false

namespace Langlands.RealReductive.InducedTrace

open private Langlands.Archimedean.sum_sq_bound_of_adjoint
  Langlands.Archimedean.sum_sq_comp_le from
  Langlands.Representation.Archimedean.CompactAveragedIntegration

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Compact
variable {G K : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  (σ : G →* (H →L[ℂ] H)) (hσ : IsContinuousRepresentation σ)
  (j : K →* G) (hj : Continuous j) (hσK : IsContinuousRepresentation (σ.comp j))
  (μ : Measure G) [μ.IsHaarMeasure] [SigmaFinite μ]

local notation "ν" => compactProbabilityHaar K

include hj in
/-- Quantitative version of the compact averaging estimate, retaining the
operator norm bound on the enlarged support. -/
private theorem compact_average_bound
    (b : HilbertBasis ι ℂ H) {C : ℝ} (hC : 0 ≤ C)
    (hcompact : ∀ (w : C_c(K, ℂ)) (s : Finset ι),
      ∑ i ∈ s, ‖integratedCompactSupportAction (σ.comp j) hσK ν w (b i)‖ ^ 2 ≤
        C * ∫ k, ‖w k‖ ^ 2 ∂ν)
    (f : C_c(G, ℂ)) {B L : ℝ} (hfL : ∀ g, ‖f g‖ ≤ L)
    (hσB : ∀ g ∈ range j * tsupport f, ‖σ g‖ ≤ B) (s : Finset ι) :
    ∑ i ∈ s, ‖integratedCompactSupportAction σ hσ μ f (b i)‖ ^ 2 ≤
      (Real.sqrt (B ^ 2 * (C * L ^ 2)) * μ.real (range j * tsupport f)) ^ 2 := by
  classical
  let T := integratedCompactSupportAction σ hσ μ f
  let S : Set G := range j * tsupport f
  have hS : IsCompact S := (isCompact_range hj).mul f.hasCompactSupport
  have hzero (g : G) (hg : g ∉ S) (k : K) : f (j k * g) = 0 := by
    by_contra hf
    apply hg
    exact ⟨j k⁻¹, ⟨k⁻¹, rfl⟩, j k * g, subset_tsupport f hf, by simp⟩
  let w := compactRightTranslatedWeight j hj f
  let A (g : G) := integratedCompactSupportAction (σ.comp j) hσK ν (w g)
  have hA (g : G) (s : Finset ι) : ∑ i ∈ s, ‖A g (b i)‖ ^ 2 ≤ C * L ^ 2 := by
    refine (hcompact (w g) s).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have hw : Integrable (fun k => ‖w g k‖ ^ 2) ν :=
      ((w g).continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc
      ∫ k, ‖w g k‖ ^ 2 ∂ν ≤ ∫ _ : K, L ^ 2 ∂ν :=
        integral_mono_ae hw (integrable_const _) (ae_of_all _ fun k =>
          pow_le_pow_left₀ (norm_nonneg _) (hfL (j k * g)) _)
      _ = L ^ 2 := by simp
  let Q (g : G) : PiLp 2 (fun _ : s => H) :=
    WithLp.toLp 2 (fun i => f g • σ g (b i))
  have hQ : Continuous Q := (PiLp.continuous_toLp 2 (fun _ : s => H)).comp
    (continuous_pi fun i =>
      f.continuous.smul (hσ.comp (continuous_id.prodMk
        (continuous_const : Continuous (fun _ : G => b i)))))
  have hQint : Integrable Q μ :=
    hQ.integrable_of_hasCompactSupport
      (HasCompactSupport.intro f.hasCompactSupport fun g hg => by
        ext i
        simp [Q, image_eq_zero_of_notMem_tsupport hg])
  let F (z : G × K) := Q (j z.2 * z.1)
  have hmul : Continuous (fun z : G × K => j z.2 * z.1) :=
    (hj.comp continuous_snd).mul continuous_fst
  have hF : Continuous F := hQ.comp hmul
  have hFzero (g : G) (hg : g ∉ S) (k : K) : F (g, k) = 0 := by
    ext i
    simp [F, Q, hzero g hg k]
  have hFint : Integrable F (μ.prod ν) :=
    hF.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hS.prod isCompact_univ) fun z hz =>
        hFzero z.1 (by simpa using hz) z.2)
  have hG (k : K) : Integrable (fun g => F (g, k)) μ := by
    exact (measurePreserving_mul_left μ (j k)).integrable_comp_of_integrable hQint
  have hK (g : G) : Integrable (fun k => F (g, k)) ν :=
    (hF.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let v : PiLp 2 (fun _ : s => H) := WithLp.toLp 2 (fun i => T (b i))
  have hleft (k : K) : (∫ g, F (g, k) ∂μ) = v := by
    ext i
    let p := PiLp.proj (𝕜 := ℂ) 2 (fun _ : s => H) i
    change p (∫ g, F (g, k) ∂μ) = T (b i)
    rw [← p.integral_comp_comm (hG k)]
    exact integral_mul_left_eq_self (fun g => f g • σ g (b i)) (j k)
  have hright (g : G) :
      (∫ k, F (g, k) ∂ν) = WithLp.toLp 2 (fun i : s => A g (σ g (b i))) := by
    ext i
    let p := PiLp.proj (𝕜 := ℂ) 2 (fun _ : s => H) i
    change p (∫ k, F (g, k) ∂ν) = A g (σ g (b i))
    rw [← p.integral_comp_comm (hK g)]
    change (∫ k, f (j k * g) • σ (j k * g) (b i) ∂ν) =
      ∫ k, f (j k * g) • σ (j k) (σ g (b i)) ∂ν
    simp only [map_mul, mul_apply_eq_comp]
  have havg : v = ∫ g in S, (∫ k, F (g, k) ∂ν) ∂μ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun g hg => by simp [hFzero g hg])]
    rw [integral_integral_swap hFint]
    simp [hleft]
  have hnorm (g : G) (hg : g ∈ S) :
      ‖∫ k, F (g, k) ∂ν‖ ≤ Real.sqrt (B ^ 2 * (C * L ^ 2)) := by
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).2
    rw [hright, PiLp.norm_sq_eq_of_L2]
    change (∑ i : s, ‖A g (σ g (b i))‖ ^ 2) ≤ _
    rw [Finset.sum_coe_sort s (fun i => ‖A g (σ g (b i))‖ ^ 2)]
    exact (Langlands.Archimedean.sum_sq_comp_le b (A g) (σ g) (hA g) s).trans
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hσB g hg) _) (by positivity))
  have hv : ‖v‖ ≤ Real.sqrt (B ^ 2 * (C * L ^ 2)) * μ.real S := by
    rw [havg]
    exact norm_setIntegral_le_of_norm_le_const hS.measure_lt_top hnorm
  have hvSq := pow_le_pow_left₀ (norm_nonneg _) hv 2
  rw [← Finset.sum_coe_sort s (fun i => ‖T (b i)‖ ^ 2)]
  simpa only [v, PiLp.norm_sq_eq_of_L2, WithLp.ofLp_toLp] using hvSq

end Compact

/-- The diagonal sums of a product are bounded in terms of two squared
Hilbert–Schmidt bounds. -/
private theorem diagonal_bound (b : HilbertBasis ι ℂ H) (A D : H →L[ℂ] H)
    {M N : ℝ} (ha : ∀ s : Finset ι, ∑ i ∈ s, ‖A (b i)‖ ^ 2 ≤ M)
    (hd : ∀ s : Finset ι, ∑ i ∈ s, ‖D (b i)‖ ^ 2 ≤ N) (s : Finset ι) :
    ‖∑ i ∈ s, ⟪b i, (A * D) (b i)⟫_ℂ‖ ≤ M + N := by
  have ha' := Langlands.Archimedean.sum_sq_bound_of_adjoint b A.adjoint (M := M)
    (by simpa only [ContinuousLinearMap.adjoint_adjoint]) s
  refine (norm_sum_le _ _).trans (le_trans ?_ (add_le_add ha' (hd s)))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  change ‖⟪b i, A (D (b i))⟫_ℂ‖ ≤ _
  rw [← A.adjoint_inner_left]
  exact (norm_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖A.adjoint (b i)‖ - ‖D (b i)‖)])

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]

/-- A pointwise convergent, locally bounded net of entire functions has entire limit. -/
theorem differentiable_limit {J : Type*} {l : Filter J} [l.NeBot] (F : J → Z → ℂ) (f : Z → ℂ)
    (hd : ∀ i, Differentiable ℂ (F i))
    (hb : ∀ S : Set Z, IsCompact S → ∃ M : ℝ, ∀ i, ∀ z ∈ S, ‖F i z‖ ≤ M)
    (ht : ∀ z, Tendsto (fun i => F i z) l (𝓝 (f z))) : Differentiable ℂ f := by
  intro x
  let S := closedBall x 1
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := hb _ (isCompact_closedBall x 3)
  have hM0 : 0 ≤ M := by
    obtain ⟨i, _⟩ := (show ∀ᶠ _ : J in l, True from Eventually.of_forall fun _ => trivial).exists
    exact (norm_nonneg _).trans (hM i x (mem_closedBall_self (by norm_num)))
  have hD (i : J) (z : Z) (hz : z ∈ S) : ‖fderiv ℂ (F i) z‖ ≤ M := by
    rw [← div_one M]
    apply norm_fderiv_le_of_forall_norm_le zero_lt_one (by norm_num : (1 : ℝ) < 2)
      (hd i).differentiableOn
    refine fun y hy => hM i y ?_
    rw [mem_closedBall]
    have hyz := mem_ball.mp hy
    have := mem_closedBall.mp hz
    linarith [dist_triangle y z x]
  let U (i : J) (z : S) := F i z
  have he : Equicontinuous U := by
    intro z
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / (M + 1), by positivity, fun y hy i => ?_⟩
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd i z) (hD i)
      (convex_closedBall x 1) z.property y.property
    change dist (F i z) (F i y) < ε
    rw [dist_comm, dist_eq_norm]
    apply h.trans_lt
    rw [← dist_eq_norm]
    change dist (y : Z) z < ε / (M + 1) at hy
    nlinarith [(lt_div_iff₀ (by positivity : 0 < M + 1)).mp hy, dist_nonneg (x := (y : Z)) (y := (z : Z))]
  have hlim : TendstoUniformlyOn F f l S := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have h := (he.tendsto_uniformFun_iff_pi l (fun z => f z)).mpr
      (tendsto_pi_nhds.mpr fun z => ht z)
    exact UniformFun.tendsto_iff_tendstoUniformly.mp h
  exact (CartanCube.differentiableOn_of_tendstoUniformlyOn isOpen_ball
    (fun i => (hd i).differentiableOn) (hlim.mono ball_subset_closedBall)).differentiableAt
      (ball_mem_nhds x zero_lt_one)

open private Langlands.RealReductive.contMDiff_from_realization from
  Langlands.Representation.RealReductive.GlobalCharacterTraceClass

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) [MeasurableSpace G] [BorelSpace G]
  (π : Z → G →* (H →L[ℂ] H)) (hπ : ∀ z, IsContinuousRepresentation (π z))
  (hB : ∀ S : Set Z, IsCompact S → ∀ D : Set G, IsCompact D →
    ∃ B : ℝ, ∀ z ∈ S, ∀ g ∈ D, ‖π z g‖ ≤ B)
  (hd : ∀ (g : G) (x : H), Differentiable ℂ (fun z => ⟪x, π z g x⟫_ℂ))
  (μ : Measure G) [μ.IsHaarMeasure]

omit [IsTopologicalGroup G] in
include hd hB in
private theorem differentiable_diagonal (f : C_c(G, ℂ)) (x : H) :
    Differentiable ℂ (fun z => ⟪x, integratedCompactSupportAction (π z) (hπ z) μ f x⟫_ℂ) := by
  let e := (Module.finBasis ℂ Z).equivFun.toContinuousLinearEquiv
  let F (a : Fin (Module.finrank ℂ Z) → ℂ) (g : G) := f g * ⟪x, π (e.symm a) g x⟫_ℂ
  have : IsFiniteMeasure (μ.restrict (tsupport f)) :=
    ⟨by simpa using f.hasCompactSupport.measure_lt_top (μ := μ)⟩
  have heq : (fun z => ⟪x, integratedCompactSupportAction (π z) (hπ z) μ f x⟫_ℂ) =
      (fun a => ∫ g in tsupport f, F a g ∂μ) ∘ e := by
    ext z
    rw [Function.comp_apply, setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun g hg => by simp [F, image_eq_zero_of_notMem_tsupport hg])]
    change (innerSL ℂ x) (∫ g, f g • π z g x ∂μ) = _
    rw [← (innerSL ℂ x).integral_comp_comm (integrable_compactSupport_action (π z) (hπ z) μ f x)]
    simp only [F, map_smul, innerSL_apply_apply, smul_eq_mul, e.symm_apply_apply]
  rw [heq]
  refine Differentiable.comp (differentiableOn_univ.mp
    (differentiableOn_integral_of_bounded _ F isOpen_univ ?_ ?_ ?_)) e.differentiable
  · intro g
    exact (differentiable_const _ |>.mul ((hd g x).comp e.symm.differentiable)).differentiableOn
  · intro a _
    have hc : Continuous (fun g => π (e.symm a) g x) :=
      (hπ _).comp (continuous_id.prodMk continuous_const)
    exact (f.continuous.mul (continuous_const.inner hc)).aestronglyMeasurable
  · intro S _ hS
    obtain ⟨B, hb⟩ := hB _ (hS.image e.symm.continuous) _ f.hasCompactSupport
    obtain ⟨L, hL⟩ := f.hasCompactSupport.isCompact_range f.continuous |>.exists_bound_of_continuousOn
      continuous_id.continuousOn
    refine ⟨|L| * (‖x‖ * (|B| * ‖x‖)), fun a ha g => ?_⟩
    by_cases hg : g ∈ tsupport f
    · unfold F
      rw [norm_mul]
      have hl : ‖f g‖ ≤ |L| := (hL _ (mem_range_self g)).trans (le_abs_self _)
      have hbg := (hb _ (mem_image_of_mem _ ha) g hg).trans (le_abs_self _)
      exact mul_le_mul hl ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((π _ g).le_of_opNorm_le hbg x) (norm_nonneg _)))
        (norm_nonneg _) (abs_nonneg _)
    · simp only [F, image_eq_zero_of_notMem_tsupport hg, zero_mul, norm_zero]
      positivity

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] (j : K →* G) (hj : Continuous j)
  (hπK : ∀ z, IsContinuousRepresentation ((π z).comp j))
  (b : HilbertBasis ι ℂ H) {C : ℝ} (hC : 0 ≤ C)
  (hcompact : ∀ (z : Z) (w : C_c(K, ℂ)) (s : Finset ι),
    ∑ i ∈ s, ‖integratedCompactSupportAction ((π z).comp j) (hπK z)
      (compactProbabilityHaar K) w (b i)‖ ^ 2 ≤ C * ∫ k, ‖w k‖ ^ 2 ∂compactProbabilityHaar K)

include hB hj hC hcompact hd in
/-- Entire traces from compact averaging, local operator bounds, and entire
matrix coefficients. -/
theorem entire_integrated_trace (f : GlobalTestFunction R) :
    (∀ z, IsTraceClass (integratedCompactSupportAction (π z) (hπ z) μ (globalTestWeight R f))) ∧
    Differentiable ℂ (fun z => operatorTrace
      (integratedCompactSupportAction (π z) (hπ z) μ (globalTestWeight R f))) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := moduleNormedRing_completeSpace 𝔸
  let := R.expChartedSpace
  let := R.lieGroup ∞
  let : T2Space G := R.isEmbedding.t2Space
  let := R.secondCountableTopology
  let := R.locallyCompactSpace
  let T (z : Z) := (integratedCompactSupportAction (π z) (hπ z) μ).comp (globalTestWeight R)
  have htc (z : Z) : IsTraceClass (T z f) :=
    isTraceClass_of_integrated_hilbertSchmidt R _ _ μ
      (isHilbertSchmidt_integratedCompactSupportAction_of_compact_bound
        (π z) (hπ z) j hj (hπK z) μ b hC (hcompact z)) f
  refine ⟨htc, differentiable_limit (l := atTop)
    (fun s : Finset ι => fun z => ∑ i ∈ s, ⟪b i, T z f (b i)⟫_ℂ) _ ?_ ?_ ?_⟩
  · intro s
    exact Differentiable.fun_sum fun i _ => differentiable_diagonal π hπ hB hd μ _ (b i)
  case refine_3 =>
    intro z
    obtain ⟨hs, he⟩ := operatorTraceBasis H (T z f) ι b (htc z)
    change Tendsto _ _ (𝓝 (operatorTrace (T z f)))
    rw [he]
    exact hs.of_norm.hasSum
  intro S hS
  have hb (a : GlobalTestFunction R) : ∃ M : ℝ, ∀ z ∈ S, ∀ s : Finset ι,
      ∑ i ∈ s, ‖T z a (b i)‖ ^ 2 ≤ M := by
    let w := globalTestWeight R a
    obtain ⟨B, h⟩ := hB S hS _ ((isCompact_range hj).mul w.hasCompactSupport)
    obtain ⟨L, hL⟩ := w.hasCompactSupport.isCompact_range w.continuous |>.exists_bound_of_continuousOn
      continuous_id.continuousOn
    exact ⟨_, fun z hz => compact_average_bound (π z) (hπ z) j hj (hπK z) μ b hC
      (hcompact z) w (L := L) (fun g => hL _ (mem_range_self g)) (h z hz)⟩
  have hreal : IsClosedLinearRealization 𝓘(ℝ, R.lieAlgebra) R.toUnits :=
    ⟨R.isClosedEmbedding, Bridge.contMDiff_coe_toUnits R, fun _ hp =>
      Langlands.RealReductive.contMDiff_from_realization R hp.contMDiff⟩
  have hf : f.val ∈ smoothCompactKernels R.lieAlgebra G := f.property
  obtain ⟨n, φ, ψ, _, hfac⟩ :=
    exists_eq_sum_gardingKernelConvolution hreal μ (U := univ) univ_mem ⟨f.val, hf⟩
  let w (a : smoothCompactKernels R.lieAlgebra G) : GlobalTestFunction R :=
    ⟨a.val, a.property⟩
  have hsum : f = ∑ i, w (gardingKernelConvolution μ (φ i) (ψ i)) := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, w] using congrArg Subtype.val hfac
  choose M hM using hb
  refine ⟨∑ i, (M (w (φ i)) + M (w (ψ i))), fun s z hz => ?_⟩
  rw [hsum, map_sum]
  simp only [sum_apply, inner_sum]
  rw [Finset.sum_comm]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have he : T z (w (gardingKernelConvolution μ (φ i) (ψ i))) = T z (w (φ i)) * T z (w (ψ i)) :=
    integratedCompactSupportAction_convolution (π z) (hπ z) μ
      (globalTestWeight R (w (φ i))) (globalTestWeight R (w (ψ i))) _ (fun x => rfl)
  rw [he]
  exact diagonal_bound b _ _ (hM _ z hz) (hM _ z hz) s

end Langlands.RealReductive.InducedTrace
