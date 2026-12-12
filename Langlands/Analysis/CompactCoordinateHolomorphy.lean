import Langlands.Analysis.ProductCoordinateScalarization
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.ContinuousMap.Compact

/-! # Holomorphic curves in compact coordinates -/

noncomputable section

open Filter Metric Set Topology
open scoped Topology

set_option autoImplicit false

namespace Langlands.Analysis

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- Continuous functions whose pullbacks along `q` are holomorphic on `U`. -/
def holomorphicPullbackSubmodule (q : ℂ → X) (U : Set ℂ) : Submodule ℂ C(X, ℂ) where
  carrier := {f | DifferentiableOn ℂ (f ∘ q) U}
  zero_mem' := differentiableOn_const (c := (0 : ℂ))
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

/-- The pullback condition is closed in the supremum norm. -/
theorem isClosed_holomorphicPullbackSubmodule (q : ℂ → X) {U : Set ℂ} (hU : IsOpen U) :
    IsClosed (holomorphicPullbackSubmodule q U : Set C(X, ℂ)) := by
  rw [isClosed_iff_frequently]
  intro f hf
  let l := 𝓝[(holomorphicPullbackSubmodule q U : Set C(X, ℂ))] f
  have : l.NeBot := frequently_iff_neBot.mp hf
  have hunif : TendstoUniformlyOn (fun g : C(X, ℂ) => g ∘ q) (f ∘ q) l U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds f hε)] with g hg z _
    exact (ContinuousMap.dist_apply_le_dist (f := f) (g := g) (q z)).trans_lt
      (by rwa [dist_comm])
  exact hunif.tendstoLocallyUniformlyOn.differentiableOn self_mem_nhdsWithin hU

/-- A continuous curve with values in `C(X, ℂ)` is holomorphic on an open set
when each scalar point evaluation of the curve is holomorphic there. -/
def CompactCoordinateHolomorphyStatement
    {X : Type*} [TopologicalSpace X] [CompactSpace X] : Prop :=
  ∀ (U : Set ℂ), IsOpen U → ∀ f : ℂ → C(X, ℂ),
    ContinuousOn f U → (∀ x, DifferentiableOn ℂ (fun z => f z x) U) →
    DifferentiableOn ℂ f U

theorem differentiableOn_continuousMap_of_apply :
    CompactCoordinateHolomorphyStatement (X := X) := by
  intro U hU f hf hpoint c hc
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hc)
  let G (w : ℂ) := (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R), (z - w)⁻¹ • f z
  have hcircle : CircleIntegrable f c R :=
    (hf.mono (sphere_subset_closedBall.trans hRU)).circleIntegrable hR.le
  have houtside (w : ℂ) (hw : w ∈ ball c R) : w ∉ sphere c |R| := by
    rw [abs_of_pos hR]
    exact fun h => hw.ne (mem_sphere.mp h)
  have hG : DifferentiableOn ℂ G (ball c R) := by
    intro w hw
    have hd := Complex.hasDerivAt_circleIntegral_sub_inv_smul hcircle (houtside w hw)
    exact (hd.differentiableAt.const_smul
      ((2 * Real.pi * Complex.I : ℂ)⁻¹)).differentiableWithinAt
  have heq : EqOn G f (ball c R) := by
    intro w hw
    ext x
    let e : C(X, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ x
    have hint : CircleIntegrable (fun z => (z - w)⁻¹ • f z) c R := by
      simpa only [zpow_neg_one] using hcircle.sub_zpow_smul (-1) (houtside w hw)
    have he := e.intervalIntegral_comp_comm hint.out
    change e (G w) = e (f w)
    have hGval : e (G w) = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ z in C(c, R), (z - w)⁻¹ • f z x := by
      dsimp only [G]
      rw [map_smul]
      unfold circleIntegral
      rw [← he]
      simp only [map_smul, e, ContinuousMap.evalCLM_apply]
    rw [hGval]
    have hdc : DiffContOnCl ℂ (fun z => f z x) (ball c R) :=
      ((hpoint x).mono (closure_ball_subset_closedBall.trans hRU)).diffContOnCl
    exact hdc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw
  exact ((hG.congr fun w hw => (heq hw).symm).differentiableAt
    (ball_mem_nhds c hR)).differentiableWithinAt

/-- A complex-linear evaluation on an embedded product-coordinate space is
holomorphic along a curve whose individual normed coordinates are holomorphic. -/
theorem differentiableOn_scalar_of_product_embedding
    {ι : Type*} {B : ι → Type*}
    [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℂ (B i)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (e : V →L[ℂ] ∀ i, B i) (he : IsEmbedding e) (L : V →L[ℂ] ℂ)
    {f : ℂ → V} {U : Set ℂ}
    (hf : ∀ i, DifferentiableOn ℂ (fun z => e (f z) i) U) :
    DifferentiableOn ℂ (fun z => L (f z)) U := by
  classical
  let er : V ≃ₗ[ℂ] e.range := LinearEquiv.ofInjective e.toLinearMap he.injective
  have her : ∀ y : e.range, e (er.symm y) = y.val := fun y =>
    congrArg Subtype.val (er.apply_symm_apply y)
  have hcont : Continuous er.symm := he.isInducing.continuous_iff.mpr (by
    simpa only [Function.comp_def, her] using
      (continuous_subtype_val : Continuous (fun y : e.range => y.val)))
  let Lr : e.range →L[ℂ] ℂ :=
    ⟨L.toLinearMap.comp er.symm.toLinearMap, L.continuous.comp hcont⟩
  obtain ⟨M, hM⟩ := Lr.exist_extension_of_finiteDimensional_range
  have hext (x : V) : M (e x) = L x := by
    have hx := congrArg (fun Q : e.range →L[ℂ] ℂ => Q (er x)) hM
    simpa [Lr, er] using hx.symm
  obtain ⟨t, R, hR⟩ := continuousLinearMap_product_factors (M.restrictScalars ℝ)
  let J : (∀ i : t, B i.val) →L[ℂ] ∀ i, B i :=
    ContinuousLinearMap.pi fun i =>
      if h : i ∈ t then
        ContinuousLinearMap.proj (⟨i, h⟩ : t)
      else 0
  have hJ (x : ∀ i, B i) : M (J (fun i => x i.val)) = M x := by
    change (M.restrictScalars ℝ) (J (fun i => x i.val)) = (M.restrictScalars ℝ) x
    rw [hR, hR]
    congr 1
    funext j
    simp [J, j.property]
  have hdiff : DifferentiableOn ℂ (fun z => (M.comp J) (fun i => e (f z) i.val)) U :=
    (M.comp J).differentiable.comp_differentiableOn (differentiableOn_pi.mpr fun i => hf i.val)
  exact hdiff.congr fun z _ => ((hJ (e (f z))).trans (hext (f z))).symm

end Langlands.Analysis
