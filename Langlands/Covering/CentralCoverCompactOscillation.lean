import Langlands.Covering.CentralCoverCompactCoordinateEstimate
import Langlands.Covering.CentralCoverSmoothLevelAction
import Langlands.Geometry.Manifold.SmoothGroupLocalOscillation

/-! # Small oscillation at fixed right level on a finite central covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter Metric Set Topology
open scoped CategoryTheory.MonObj ContDiff Manifold Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Geometry.Manifold

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {L : Subgroup E} (hL : IsFiniteLevelSubgroup π L)
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "Ai" => InfiniteAdelicGroupPoints F G
local notation "W" => smoothModel F d
local notation "IG" => 𝓘(ℝ, W)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "J" => Fin (Module.finrank ℝ W)
local notation "act" => coverSmoothLevelEnvelopingAction hπ hsmooth hcalc hL

/-- On a compact set of basepoints, bounds on finitely many archimedean derivatives on a
larger compact set control oscillation on a common open right neighborhood at fixed level. -/
def CoverCompactOscillationStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  letI := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  ∀ K : Set E, IsCompact K →
    ∃ (T : Set E) (X : J → W), IsCompact T ∧
      ∀ C ε : ℝ, 0 ≤ C → 0 < ε →
      ∃ V : Set E, IsOpen V ∧ 1 ∈ V ∧
        ∀ (f : coverSmoothLevel π L) (s : ℝ), 0 ≤ s →
        (∀ x ∈ T, ∀ j, ‖(act (coverDirectionalEnveloping hsmooth (X j)) f).val x‖ ≤ C * s) →
        ∀ x ∈ K, ∀ y ∈ V, ‖f.val (x * y) - f.val x‖ ≤ ε * s

set_option maxHeartbeats 850000 in
theorem coverCompactOscillation : CoverCompactOscillationStatement hπ hL hsmooth hcalc := by
  classical
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup IG (minSmoothness ℝ 3) Ai := LieGroup.of_le (n := ∞) (by simp)
  intro K hK
  obtain ⟨o, ho, hπo⟩ := hπ.isCoveringMap.isLocalHomeomorph (1 : E)
  have ho₁ : o (1 : E) = 1 := (congrFun hπo 1).symm.trans (map_one π)
  let O := ofInfinite F G ⁻¹' o.target
  have hO : IsOpen O := o.open_target.preimage (ofInfinite F G).continuous
  have hO₁ : 1 ∈ O := by
    change ofInfinite F G 1 ∈ o.target
    rw [map_one, ← ho₁]
    exact o.map_source ho
  let lift (y : Ai) := o.symm (ofInfinite F G y)
  have hLift : ContinuousOn lift O :=
    o.continuousOn_symm.comp (ofInfinite F G).continuous.continuousOn (fun _ hy => hy)
  have hLiftπ (y : Ai) (hy : y ∈ O) : π (lift y) = ofInfinite F G y :=
    (congrFun hπo _).trans (o.right_inv hy)
  have hLift₁ : lift 1 = 1 := by
    change o.symm (ofInfinite F G 1) = 1
    rw [map_one, ← ho₁, o.left_inv ho]
  let e := extChartAt IG (1 : Ai)
  let a := e 1
  let ψ : W → Ai := e.symm
  have he : (1 : Ai) ∈ e.source := mem_extChartAt_source _
  have ha : a ∈ e.target := e.map_source he
  have hψ₁ : ψ a = 1 := e.left_inv he
  have hE : IsOpen e.target := isOpen_extChartAt_target (I := IG) (1 : Ai)
  have hψ : ContMDiffOn IG IG ∞ ψ e.target := contMDiffOn_extChartAt_symm (1 : Ai)
  have hNear : e.target ∩ ψ ⁻¹' O ∈ 𝓝 a := by
    refine inter_mem (hE.mem_nhds ha) ((hψ.continuousOn.continuousAt (hE.mem_nhds ha)) ?_)
    rw [hψ₁]
    exact hO.mem_nhds hO₁
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hNear
  let B := closedBall a (r / 2)
  have hB : IsCompact B := isCompact_closedBall _ _
  have hBT : B ⊆ e.target ∩ ψ ⁻¹' O := (closedBall_subset_ball (half_lt_self hr)).trans hsub
  have hψB : ContinuousOn ψ B := hψ.continuousOn.mono (hBT.trans inter_subset_left)
  let T := K * ((lift ∘ ψ) '' B)
  have hT : IsCompact T := hK.mul (hB.image_of_continuousOn
    (hLift.comp hψB (hBT.trans inter_subset_right)))
  obtain ⟨X, A, hA, hder⟩ := exists_invariantDerivativeExpansion ψ hE hψ
  have hcoeff (j : J) : ∃ D : ℝ, 0 ≤ D ∧ ∀ z ∈ B, ‖A j z‖ ≤ D := by
    obtain ⟨D, hD⟩ := (hB.image_of_continuousOn
      ((hA j).continuousOn.norm.mono (hBT.trans inter_subset_left))).bddAbove
    exact ⟨max 0 D, le_max_left _ _, fun z hz => (hD ⟨z, hz, rfl⟩).trans (le_max_right _ _)⟩
  choose D hD hDbound using hcoeff
  let M := ∑ j, D j
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => hD j
  refine ⟨T, X, hT, fun C ε hC hε => ?_⟩
  let δ := min (r / 2) (ε / (1 + M * C))
  have hMC : 0 ≤ M * C := mul_nonneg hM hC
  have hδ : 0 < δ := lt_min (half_pos hr) (div_pos hε (by positivity))
  let U := e.source ∩ e ⁻¹' ball a δ
  have hU : IsOpen U := isOpen_extChartAt_preimage' (I := IG) (1 : Ai) isOpen_ball
  have hU₁ : (1 : Ai) ∈ U := ⟨he, mem_ball_self hδ⟩
  let p (y : E) := infinite F G (π y)
  let rem (y : E) := (lift (p y))⁻¹ * y
  have hp : Tendsto p (𝓝 (1 : E)) (𝓝 1) := by
    have hc : Continuous p := (infinite F G).continuous.comp hπ.isCoveringMap.continuous
    have hp₁ : p 1 = 1 := by simp only [p, map_one]
    simpa only [hp₁] using hc.continuousAt (x := (1 : E)).tendsto
  have hl : Tendsto lift (𝓝 (1 : Ai)) (𝓝 1) := by
    simpa only [hLift₁] using (hLift.continuousAt (hO.mem_nhds hO₁)).tendsto
  have hrem : Tendsto rem (𝓝 (1 : E)) (𝓝 1) := by
    change Tendsto (fun y => ((lift ∘ p) y)⁻¹ * id y) (𝓝 (1 : E)) (𝓝 1)
    simpa only [inv_one, one_mul] using (hl.comp hp).inv.mul tendsto_id
  obtain ⟨N, hN, hNlevel⟩ := hL.2
  have hpU : ∀ᶠ y in 𝓝 (1 : E), p y ∈ U := hp (hU.mem_nhds hU₁)
  have hpO : ∀ᶠ y in 𝓝 (1 : E), p y ∈ O := hp (hO.mem_nhds hO₁)
  have hremN : ∀ᶠ y in 𝓝 (1 : E), rem y ∈ N := hrem hN
  obtain ⟨V, hV, hVo, hV₁⟩ := mem_nhds_iff.mp (hpU.and (hpO.and hremN))
  refine ⟨V, hVo, hV₁, fun f s hs hbound x hx y hy => ?_⟩
  obtain ⟨hyU, hyO, hyN⟩ := hV hy
  have hyLevel : rem y ∈ L := by
    apply hNlevel _ hyN
    simp only [rem, map_mul, map_inv, hLiftπ _ hyO, infinite_ofInfinite, p, inv_mul_cancel]
  have hyDecomp : lift (p y) * rem y = y := mul_inv_cancel_left ..
  rw [← hyDecomp, ← mul_assoc, f.property.2.2 _ hyLevel]
  let g (z : W) := f.val (x * lift (ψ z))
  have hg (z : W) (hz : z ∈ B) :
      DifferentiableAt ℝ g z ∧ ‖fderiv ℝ g z‖ ≤ M * (C * s) := by
    have hzE : z ∈ e.target := (hBT hz).1
    have hzO : ψ z ∈ O := (hBT hz).2
    let b := x * lift (ψ z)
    let hf := isSmoothFunction_of_coverSmoothLevel hL f
    obtain ⟨a₀, ha₀⟩ := hf.2.1 b
    let a₁ (t : Ai) : ℂ := a₀.val ((ψ z)⁻¹ * t)
    have haSmooth : ContMDiff IG IC ∞ a₀.val :=
      (isPlotSmooth_iff_contMDiff F G hsmooth _).mp a₀.property
    have ha₁ : ContMDiff IG IC ∞ a₁ := haSmooth.comp (contMDiff_const.mul contMDiff_id)
    have hψz := hψ.continuousOn.continuousAt (hE.mem_nhds hzE)
    let q (t : W) := (lift (ψ z))⁻¹ * lift (ψ t)
    have hq : Tendsto q (𝓝 z) (𝓝 1) := by
      have hqCont : ContinuousAt q z :=
        continuousAt_const.mul ((hLift.continuousAt (hO.mem_nhds hzO)).comp hψz)
      simpa only [q, inv_mul_cancel] using hqCont.tendsto
    have hgEq : g =ᶠ[𝓝 z] a₁ ∘ ψ := by
      filter_upwards [hq (ha₀.eventually_apply_infinite hπ hL f.property.2.2),
        hψz (hO.mem_nhds hzO)] with t ht htO
      change f.val (b * q t) = a₀.val (infinite F G (π (q t))) at ht
      simpa only [g, b, q, a₁, Function.comp_apply, mul_assoc, mul_inv_cancel_left,
        map_mul, map_inv, hLiftπ _ hzO, hLiftπ _ htO, infinite_ofInfinite] using ht
    have hgDer := (hder a₁ ha₁ z hzE).congr_of_eventuallyEq hgEq
    refine ⟨hgDer.differentiableAt, ?_⟩
    have hDir (j : J) : groupDirectionalValue IG (X j) a₁ (ψ z) =
        (act (coverDirectionalEnveloping hsmooth (X j)) f).val b := by
      rw [coverSmoothLevelEnvelopingAction_apply, coverEnvelopingValue_of_slice hcalc hπ hf _ ha₀,
        coverDirectionalEnveloping, plotSmoothEnvelopingAction_real_generator,
        plotSmoothDifferential_apply]
      change groupDirectionalValue IG (X j) (fun t => a₀.val ((ψ z)⁻¹ * t)) (ψ z) = _
      rw [groupDirectionalValue_leftTranslation, inv_mul_cancel]
      rfl
    rw [hgDer.fderiv]
    calc
      _ ≤ ∑ j, ‖(A j z).smulRight (groupDirectionalValue IG (X j) a₁ (ψ z))‖ := norm_sum_le _ _
      _ ≤ ∑ j, D j * (C * s) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [ContinuousLinearMap.norm_smulRight_apply, hDir]
        exact mul_le_mul (hDbound j z hz) (hbound b ⟨x, hx, _, ⟨z, hz, rfl⟩, rfl⟩ j)
          (norm_nonneg _) (hD j)
      _ = _ := (Finset.sum_mul ..).symm
  have hyB : e (p y) ∈ B :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_left _ _))) hyU.2
  have haB : a ∈ B := mem_closedBall_self (half_pos hr).le
  have hmean := (convex_closedBall a (r / 2)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hg z hz).1) (fun z hz => (hg z hz).2) haB hyB
  change ‖f.val (x * lift (ψ (e (p y)))) - f.val (x * lift (ψ a))‖ ≤
    M * (C * s) * ‖e (p y) - a‖ at hmean
  rw [show ψ (e (p y)) = p y from e.left_inv hyU.1, hψ₁, hLift₁, mul_one] at hmean
  have hdist : ‖e (p y) - a‖ ≤ ε / (1 + M * C) :=
    (by simpa only [mem_ball, dist_eq_norm] using (show e (p y) ∈ ball a δ from hyU.2) :
      ‖e (p y) - a‖ < δ).le.trans (min_le_right _ _)
  have hsmall : M * C * ‖e (p y) - a‖ ≤ ε := by
    calc
      _ ≤ (1 + M * C) * ‖e (p y) - a‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
      _ ≤ ε := by
        rw [mul_comm]
        exact (le_div_iff₀ (by positivity)).mp hdist
  exact hmean.trans (calc
    _ = (M * C * ‖e (p y) - a‖) * s := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hs)

end Langlands.Covering.CentralCover
