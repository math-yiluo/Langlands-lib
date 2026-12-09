import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact

/-! # Smooth maps into continuous functions on a compact set -/

open Filter Set
open scoped ContDiff Topology

noncomputable section

set_option autoImplicit false

namespace Langlands.Analysis

section Topological

variable {V W F : Type*} [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace F] [Zero F]

/-- Regard a slice of a function on a product as a continuous function on a
    subset of the second factor, using zero if that slice is discontinuous. -/
def compactSlice (k : Set W) (f : V × W → F) (x : V) : C(k, F) :=
  ContinuousMap.mkD (fun y : k => f (x, y)) 0

theorem compactSlice_apply {s : Set V} {t k : Set W} (hkt : k ⊆ t) {f : V × W → F}
    (hf : ContinuousOn f (s ×ˢ t)) {x : V} (hx : x ∈ s) (y : k) :
    compactSlice k f x y = f (x, y) := by
  have h : Continuous (fun y : k => f (x, y)) :=
    hf.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      (fun z => ⟨hx, hkt z.property⟩)
  rw [compactSlice, ContinuousMap.mkD_of_continuous h]
  rfl

theorem continuousOn_compactSlice {s : Set V} {t k : Set W} (hkt : k ⊆ t) {f : V × W → F}
    (hf : ContinuousOn f (s ×ˢ t)) :
    ContinuousOn (compactSlice k f) s :=
  ContinuousMap.continuousOn_mkD_restrict_of_uncurry (fun x y => f (x, y)) 0
    (hf.mono (prod_mono subset_rfl hkt))

end Topological

universe u v w

section Derivative

variable {V : Type u} {W : Type w} {F : Type (max u v)} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]

private def pointwiseApply (f : C(Y, V →L[ℝ] F)) : V →L[ℝ] C(Y, F) :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun y => f y v, (ContinuousLinearMap.apply ℝ F v).continuous.comp f.continuous⟩
      map_add' := fun x y => ContinuousMap.ext fun a => (f a).map_add x y
      map_smul' := fun c x => ContinuousMap.ext fun a => (f a).map_smul c x }
    ‖f‖ (fun v => (ContinuousMap.norm_le _ (by positivity)).mpr fun y =>
      ((f y).le_opNorm v).trans <|
        mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f y) (norm_nonneg v))

private def pointwiseApplyCLM : C(Y, V →L[ℝ] F) →L[ℝ] V →L[ℝ] C(Y, F) :=
  LinearMap.mkContinuous
    { toFun := fun f : C(Y, V →L[ℝ] F) => pointwiseApply f
      map_add' := fun f g => ContinuousLinearMap.ext fun v => ContinuousMap.ext fun y => rfl
      map_smul' := fun c f => ContinuousLinearMap.ext fun v => ContinuousMap.ext fun y => rfl }
    1 (fun f => by
      rw [one_mul]
      change ‖pointwiseApply f‖ ≤ ‖f‖
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
      intro v
      exact (ContinuousMap.norm_le _ (by positivity)).mpr fun y =>
        ((f y).le_opNorm v).trans <|
          mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f y) (norm_nonneg v))

set_option backward.isDefEq.respectTransparency.types false in
omit [NormedSpace ℝ W] in
private theorem hasFDerivAt_compactSlice {s : Set V} {t k : Set W} [CompactSpace k]
    (hs : IsOpen s) (hkt : k ⊆ t) {f : V × W → F} {g : V × W → V →L[ℝ] F}
    (hf : ContinuousOn f (s ×ˢ t)) (hg : ContinuousOn g (s ×ˢ t))
    (hd : ∀ x ∈ s, ∀ y ∈ t, HasFDerivAt (fun z => f (z, y)) (g (x, y)) x)
    {x : V} (hx : x ∈ s) :
    HasFDerivAt (compactSlice k f) (pointwiseApplyCLM (compactSlice k g x)) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hc := (continuousOn_compactSlice hkt hg x hx).continuousAt (hs.mem_nhds hx)
  have hnear : ∀ᶠ z in 𝓝 x, z ∈ s ∧ dist (compactSlice k g z) (compactSlice k g x) < ε := by
    have hdist : ∀ᶠ z in 𝓝 x, dist (compactSlice k g z) (compactSlice k g x) < ε :=
      (Metric.continuousAt_iff' (f := compactSlice k g)).mp hc ε hε
    exact Filter.Eventually.and (hs.mem_nhds hx) hdist
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  filter_upwards [Metric.ball_mem_nhds x hδ] with z hz
  have hxball : x ∈ Metric.ball x δ := Metric.mem_ball_self hδ
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr fun y => ?_
  have hy : (y : W) ∈ t := hkt y.property
  have hgx : compactSlice k g x y = g (x, y) := compactSlice_apply hkt hg hx y
  have hgδ (u : V) (hu : u ∈ Metric.ball x δ) : ‖g (u, y) - g (x, y)‖ ≤ ε := by
    have h := ContinuousMap.dist_apply_le_dist
      (f := compactSlice k g u) (g := compactSlice k g x) y
    rw [compactSlice_apply hkt hg (hball hu).1, hgx, dist_eq_norm] at h
    exact h.trans (hball hu).2.le
  have hrem (u : V) (hu : u ∈ Metric.ball x δ) :
      HasFDerivWithinAt (fun z => f (z, y) - g (x, y) z) (g (u, y) - g (x, y))
        (Metric.ball x δ) u :=
    ((hd u (hball hu).1 y hy).sub (g (x, y)).hasFDerivAt).hasFDerivWithinAt
  have hmv := (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le hrem hgδ hxball hz
  change ‖compactSlice k f z y - compactSlice k f x y - (compactSlice k g x y) (z - x)‖ ≤ _
  rw [compactSlice_apply hkt hf (hball hz).1, compactSlice_apply hkt hf hx, hgx, map_sub]
  convert hmv using 2
  abel

-- In the induction the codomain changes to a space of continuous linear maps.
private theorem contDiffOn_compactSlice_aux (m : ℕ) {s : Set V} {t k : Set W} [CompactSpace k]
    (hs : IsOpen s) (ht : IsOpen t) (hkt : k ⊆ t) {f : V × W → F}
    (hf : ContDiffOn ℝ m f (s ×ˢ t)) : ContDiffOn ℝ m (compactSlice k f) s := by
  induction m generalizing F with
  | zero =>
    simpa only [Nat.cast_zero, contDiffOn_zero] using continuousOn_compactSlice hkt hf.continuousOn
  | succ m ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    let inl := ContinuousLinearMap.inl ℝ V W
    let g (z : V × W) := (fderiv ℝ f z).comp inl
    have hg : ContDiffOn ℝ m g (s ×ˢ t) := by
      let compInl := (ContinuousLinearMap.compL ℝ V (V × W) F).flip inl
      have hcomp : ContDiff ℝ m (⇑compInl) := compInl.contDiff
      exact ContDiff.comp_contDiffOn hcomp (hf.fderiv_of_isOpen (hs.prod ht) (by simp))
    have hd (x : V) (hx : x ∈ s) (y : W) (hy : y ∈ t) :
        HasFDerivAt (fun z => f (z, y)) (g (x, y)) x := by
      have h := (hf.differentiableOn (by simp) (x, y) ⟨hx, hy⟩).differentiableAt
        ((hs.prod ht).mem_nhds ⟨hx, hy⟩)
      exact h.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y)
    have hF (x : V) (hx : x ∈ s) :=
      hasFDerivAt_compactSlice hs hkt hf.continuousOn hg.continuousOn hd hx
    refine ⟨fun x hx => (hF x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    let applySlice : C(k, V →L[ℝ] F) →L[ℝ] V →L[ℝ] C(k, F) := pointwiseApplyCLM
    have happly : ContDiff ℝ m (⇑applySlice) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := C(k, V →L[ℝ] F))
        (F := V →L[ℝ] C(k, F)) applySlice
    exact (ContDiff.comp_contDiffOn happly (ih hg)).congr (fun x hx => (hF x hx).fderiv)

end Derivative

variable {V : Type u} {W : Type w} {F : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A jointly `C^m` function on a product of open sets is `C^m` into the
    supremum norm on every compact subset of the second open set. -/
theorem contDiffOn_compactSlice (m : ℕ) {s : Set V} {t k : Set W} [CompactSpace k]
    (hs : IsOpen s) (ht : IsOpen t) (hkt : k ⊆ t) {f : V × W → F}
    (hf : ContDiffOn ℝ m f (s ×ˢ t)) : ContDiffOn ℝ m (compactSlice k f) s := by
  let e : ULift.{u} F ≃L[ℝ] F := ContinuousLinearEquiv.ulift
  let lift (z : V × W) := e.symm (f z)
  have hlift : ContDiffOn ℝ m lift (s ×ˢ t) := by
    have he : ContDiff ℝ m (⇑e.symm) := e.symm.contDiff
    exact he.comp_contDiffOn hf
  have hslice := contDiffOn_compactSlice_aux m hs ht hkt hlift
  let down := e.toContinuousLinearMap.compLeftContinuous ℝ k
  have hdown : ContDiff ℝ m (⇑down) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := C(k, ULift.{u} F)) (F := C(k, F)) down
  apply (hdown.comp_contDiffOn hslice).congr
  intro x hx
  ext y
  change compactSlice k f x y = e (compactSlice k lift x y)
  rw [compactSlice_apply hkt hf.continuousOn hx, compactSlice_apply hkt hlift.continuousOn hx]
  exact (e.apply_symm_apply _).symm

/-- A jointly smooth function gives a smooth compact slice. -/
theorem contDiffOn_top_compactSlice {s : Set V} {t k : Set W} [CompactSpace k] (hs : IsOpen s)
    (ht : IsOpen t) (hkt : k ⊆ t) {f : V × W → F}
    (hf : ContDiffOn ℝ ∞ f (s ×ˢ t)) : ContDiffOn ℝ ∞ (compactSlice k f) s :=
  contDiffOn_infty.mpr fun m => contDiffOn_compactSlice m hs ht hkt (hf.of_le (by simp))

end Langlands.Analysis
