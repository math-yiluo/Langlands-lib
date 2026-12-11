import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact

/-! # Smooth postcomposition on continuous maps from a compact space -/

open Filter
open scoped ContDiff Topology

noncomputable section

set_option autoImplicit false

namespace Langlands.Analysis

universe u v w

variable {K : Type w} [TopologicalSpace K] [CompactSpace K]
  {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A continuous family of operators acts pointwise on continuous maps. -/
def continuousMapPointwiseApply : C(K, V →L[ℝ] W) →L[ℝ] C(K, V) →L[ℝ] C(K, W) := by
  let pointwise (g : C(K, V →L[ℝ] W)) : C(K, V) →ₗ[ℝ] C(K, W) :=
    { toFun := fun h => ⟨fun x => g x (h x), g.continuous.clm_apply h.continuous⟩
      map_add' := fun h k => ContinuousMap.ext fun x => (g x).map_add (h x) (k x)
      map_smul' := fun c h => ContinuousMap.ext fun x => (g x).map_smul c (h x) }
  have hbound (g : C(K, V →L[ℝ] W)) (h : C(K, V)) : ‖pointwise g h‖ ≤ ‖g‖ * ‖h‖ :=
    (ContinuousMap.norm_le _ (by positivity)).mpr fun x =>
      ((g x).le_opNorm (h x)).trans
        (mul_le_mul (ContinuousMap.norm_coe_le_norm g x) (ContinuousMap.norm_coe_le_norm h x)
          (norm_nonneg (h x)) (norm_nonneg g))
  let applyFamily (g : C(K, V →L[ℝ] W)) :=
    (pointwise g).mkContinuous ‖g‖ (hbound g)
  exact LinearMap.mkContinuous
    { toFun := applyFamily
      map_add' := fun g h => ContinuousLinearMap.ext fun k => ContinuousMap.ext fun x => rfl
      map_smul' := fun c g => ContinuousLinearMap.ext fun k => ContinuousMap.ext fun x => rfl }
    1 (fun g => by
      change ‖applyFamily g‖ ≤ 1 * ‖g‖
      simpa only [one_mul] using
        (pointwise g).mkContinuous_norm_le (norm_nonneg g) (hbound g))

@[simp]
theorem continuousMapPointwiseApply_apply (g : C(K, V →L[ℝ] W)) (h : C(K, V)) (x : K) :
    continuousMapPointwiseApply g h x = g x (h x) := rfl

/-- The derivative of postcomposition is pointwise application of the derivative. -/
theorem hasFDerivAt_continuousMap_postcomp {f : V → W} (hf : ContDiff ℝ 1 f) (g : C(K, V)) :
    HasFDerivAt (fun h : C(K, V) => (⟨f, hf.continuous⟩ : C(V, W)).comp h)
      (continuousMapPointwiseApply
        ((⟨fderiv ℝ f, hf.continuous_fderiv one_ne_zero⟩ : C(V, V →L[ℝ] W)).comp g)) g := by
  let Df : C(V, V →L[ℝ] W) := ⟨fderiv ℝ f, hf.continuous_fderiv one_ne_zero⟩
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hdist : ∀ᶠ h : C(K, V) in 𝓝 g, dist (Df.comp h) (Df.comp g) < ε :=
    Metric.continuousAt_iff'.mp (ContinuousMap.continuous_postcomp Df).continuousAt ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hdist
  filter_upwards [Metric.ball_mem_nhds g hδ] with h hh
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr fun x => ?_
  have hDf (z : V) (hz : z ∈ Metric.ball (g x) δ) :
      ‖fderiv ℝ f z - fderiv ℝ f (g x)‖ ≤ ε := by
    let k : C(K, V) := g + ContinuousMap.const K (z - g x)
    have hk : k ∈ Metric.ball g δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hnorm : ‖k - g‖ ≤ ‖z - g x‖ :=
        (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun y => by
          change ‖g y + (z - g x) - g y‖ ≤ _
          rw [add_sub_cancel_left]
      exact hnorm.trans_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hz)
    have heval := ContinuousMap.dist_apply_le_dist (f := Df.comp k) (g := Df.comp g) x
    rw [dist_eq_norm] at heval
    change ‖fderiv ℝ f (g x + (z - g x)) - fderiv ℝ f (g x)‖ ≤ _ at heval
    rw [add_sub_cancel] at heval
    exact heval.trans (hball hk).le
  have hrem (z : V) (_ : z ∈ Metric.ball (g x) δ) :
      HasFDerivWithinAt (fun y => f y - fderiv ℝ f (g x) y)
        (fderiv ℝ f z - fderiv ℝ f (g x)) (Metric.ball (g x) δ) z :=
    (((hf.differentiable one_ne_zero) z).hasFDerivAt.sub
      (fderiv ℝ f (g x)).hasFDerivAt).hasFDerivWithinAt
  have hpoint : h x ∈ Metric.ball (g x) δ :=
    (ContinuousMap.dist_apply_le_dist (f := h) (g := g) x).trans_lt hh
  have hmv := (convex_ball (g x) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hrem hDf (Metric.mem_ball_self hδ) hpoint
  have hpointNorm : ‖h x - g x‖ ≤ ‖h - g‖ := ContinuousMap.norm_coe_le_norm (h - g) x
  change ‖f (h x) - f (g x) - fderiv ℝ f (g x) (h x - g x)‖ ≤ _
  apply le_trans _ (mul_le_mul_of_nonneg_left hpointNorm hε.le)
  rw [map_sub]
  convert hmv using 2
  abel

private theorem contDiff_continuousMap_postcomp_nat {W : Type (max u v)}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (n : ℕ) {f : V → W}
    (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun h : C(K, V) => (⟨f, hf.continuous⟩ : C(V, W)).comp h) := by
  induction n generalizing W with
  | zero =>
    simpa only [Nat.cast_zero, contDiff_zero] using
      (ContinuousMap.continuous_postcomp (⟨f, hf.continuous⟩ : C(V, W)) :
        Continuous ((⟨f, hf.continuous⟩ : C(V, W)).comp : C(K, V) → C(K, W)))
  | succ n ih =>
    simp only [Nat.cast_succ, contDiff_succ_iff_fderiv]
    have hf₁ : ContDiff ℝ 1 f := hf.of_le (by simp)
    have hd := fun g : C(K, V) => hasFDerivAt_continuousMap_postcomp hf₁ g
    refine ⟨fun g => (hd g).differentiableAt, by simp, ?_⟩
    have hdf : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right (by rw [Nat.cast_succ])
    have h := continuousMapPointwiseApply.contDiff.comp (ih hdf)
    convert h using 1
    funext g
    exact (hd g).fderiv

/-- Postcomposition by a smooth map is smooth for the supremum norms. -/
theorem contDiff_continuousMap_postcomp {f : V → W} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun h : C(K, V) => (⟨f, hf.continuous⟩ : C(V, W)).comp h) := by
  let lift : W ≃L[ℝ] ULift.{u} W := ContinuousLinearEquiv.ulift.symm
  let lifted : V → ULift.{u} W := fun x => lift (f x)
  have hlifted : ContDiff ℝ ∞ lifted := lift.contDiff.comp hf
  rw [contDiff_infty]
  intro n
  let down : C(K, ULift.{u} W) →L[ℝ] C(K, W) :=
    continuousMapPointwiseApply (ContinuousMap.const K lift.symm.toContinuousLinearMap)
  have h := down.contDiff.comp (contDiff_continuousMap_postcomp_nat n (contDiff_infty.mp hlifted n))
  convert h using 1
  funext g
  ext x
  exact (lift.symm_apply_apply (f (g x))).symm

end Langlands.Analysis
