import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Differentiation of continuous families on compact spaces -/

noncomputable section

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Langlands.Analysis

variable {X Y K : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [TopologicalSpace K] [CompactSpace K]

/-- Pointwise complex derivatives that vary continuously in the point and the compact
parameter give a derivative in the supremum norm. -/
theorem differentiableOn_continuousFamily {U : Set X} (hU : IsOpen U)
    {F : X → C(K, Y)} {D : X → K → X →L[ℂ] Y}
    (hD : ContinuousOn D.uncurry (U ×ˢ (univ : Set K)))
    (hF : ∀ x ∈ U, ∀ t, HasFDerivAt (fun z => F z t) (D x t) x) :
    DifferentiableOn ℂ F U := by
  intro x hx
  let d : C(K, X →L[ℂ] Y) :=
    ⟨D x, hD.comp_continuous (f := fun t => (x, t))
      (continuous_const.prodMk continuous_id) (fun t => ⟨hx, mem_univ t⟩)⟩
  let l : X →ₗ[ℂ] C(K, Y) :=
    { toFun := fun v => ⟨fun t => d t v, d.continuous.clm_apply continuous_const⟩
      map_add' := fun v w => by ext t; exact (d t).map_add v w
      map_smul' := fun c v => by ext t; exact (d t).map_smul c v }
  let L : X →L[ℂ] C(K, Y) := l.mkContinuous ‖d‖ (fun v =>
    ((l v).norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 (fun t =>
      (d t).le_opNorm v |>.trans
        (mul_le_mul_of_nonneg_right (d.norm_coe_le_norm t) (norm_nonneg v))))
  have hL (v : X) (t : K) : L v t = D x t v := rfl
  suffices HasFDerivAt F L x from this.differentiableAt.differentiableWithinAt
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨V, hV, hnear⟩ := isCompact_univ.mem_uniformity_of_prod hD hx
    (Metric.dist_mem_uniformity hε :
      {p : (X →L[ℂ] Y) × (X →L[ℂ] Y) | dist p.1 p.2 < ε} ∈ uniformity _)
  rw [hU.nhdsWithin_eq hx] at hV
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hV (hU.mem_nhds hx))
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  apply ((F y - F x - L (y - x)).norm_le (mul_nonneg hε.le (norm_nonneg _))).2
  intro t
  have hbound := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z => F z t - D x t z) (f' := fun z => D z t - D x t)
    (fun z hz => ((hF z (hball hz).2 t).sub (D x t).hasFDerivAt).hasFDerivWithinAt)
    (fun z hz => by
      have h := hnear z (hball hz).1 t (mem_univ t)
      change dist (D z t) (D x t) < ε at h
      exact (dist_eq_norm (D z t) (D x t) ▸ h).le)
    (convex_ball x r) (Metric.mem_ball_self hr) hy
  change ‖F y t - F x t - L (y - x) t‖ ≤ ε * ‖y - x‖
  rw [hL, map_sub]
  convert hbound using 2
  abel

end Langlands.Analysis
