import Langlands.Analysis.SmoothIntervalParameterIntegral

/-! # Smooth interval integrals on open parameter domains -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

set_option autoImplicit false

namespace Langlands.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth family on an open product may be integrated over an interval contained in
its second factor. Each directional derivative is the integral of the corresponding
parameter derivative. -/
theorem contDiffOn_intervalIntegral_with_fderiv {s : Set E} {t : Set ℝ} (hs : IsOpen s)
    (ht : IsOpen t) {a b : ℝ} (hab : a ≤ b) (hI : Icc a b ⊆ t) {h : E × ℝ → F}
    (hh : ContDiffOn ℝ ∞ h (s ×ˢ t)) :
    ContDiffOn ℝ ∞ (fun x => ∫ y in a..b, h (x, y)) s ∧
      ∀ x ∈ s, ∀ v : E, fderiv ℝ (fun x => ∫ y in a..b, h (x, y)) x v =
        ∫ y in a..b, fderiv ℝ (fun x => h (x, y)) x v := by
  classical
  let S := Icc a b
  have : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_Icc
  let μ : Measure S := volume.comap Subtype.val
  have hS : MeasurableSet S := measurableSet_Icc
  have : IsFiniteMeasure μ := ⟨by
    change volume.comap (Subtype.val : S → ℝ) univ < ⊤
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun u hu => (MeasurableEmbedding.subtype_coe hS).measurableSet_image' hu) _
      MeasurableSet.univ, image_univ, Subtype.range_coe]
    exact isCompact_Icc.measure_lt_top⟩
  let j : C(S, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hslice (x : E) (hx : x ∈ s) : Continuous (fun u : S => h (x, u.val)) :=
    hh.continuousOn.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      (fun u => ⟨hx, hI u.property⟩)
  let H (x : E) : C(S, F) := if hx : x ∈ s then ⟨_, hslice x hx⟩ else 0
  have hH (x : E) (hx : x ∈ s) (u : S) : H x u = h (x, u.val) := by simp [H, hx]
  have hHs : ContDiffOn ℝ ∞ H s :=
    contDiffOn_infty_compactFamily_of_joint j hs ht (fun u => hI u.property) hh hH
  let L : C(S, F) →L[ℝ] F := compactContinuousIntegralCLM μ
  have he (x : E) (hx : x ∈ s) : (∫ y in a..b, h (x, y)) = L (H x) := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    change (∫ y in Icc a b, h (x, y)) = ∫ u, H x u ∂μ
    simp only [hH x hx]
    exact (integral_subtype_comap hS (fun y => h (x, y))).symm
  refine ⟨(L.contDiff.comp_contDiffOn hHs).congr he, fun x hx v => ?_⟩
  have hDx : HasFDerivAt H (fderiv ℝ H x) x :=
    ((hHs.contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hComp : HasFDerivAt (fun x => ∫ y in a..b, h (x, y)) (L.comp (fderiv ℝ H x)) x := by
    apply (L.hasFDerivAt.comp x hDx).congr_of_eventuallyEq
    filter_upwards [hs.mem_nhds hx] with y hy
    exact he y hy
  have hEval (u : S) : fderiv ℝ (fun x => h (x, u.val)) x v = fderiv ℝ H x v u := by
    have hE := (ContinuousMap.evalCLM ℝ u).hasFDerivAt.comp x hDx
    have hD : HasFDerivAt (fun x => h (x, u.val))
        ((ContinuousMap.evalCLM ℝ u).comp (fderiv ℝ H x)) x := by
      apply hE.congr_of_eventuallyEq
      filter_upwards [hs.mem_nhds hx] with y hy
      exact (hH y hy u).symm
    rw [hD.fderiv]
    rfl
  rw [hComp.fderiv, ContinuousLinearMap.comp_apply, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc, ← integral_subtype_comap hS]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => (hEval u).symm)

/-- It suffices that the smooth family be defined on an open neighbourhood of the
parameter set times the compact interval. -/
theorem contDiffOn_intervalIntegral_open_domain {s : Set E} (hs : IsOpen s)
    {a b : ℝ} (hab : a ≤ b) {Ω : Set (E × ℝ)} (hΩ : IsOpen Ω) (hsub : s ×ˢ Icc a b ⊆ Ω)
    {h : E × ℝ → F} (hh : ContDiffOn ℝ ∞ h Ω) :
    ContDiffOn ℝ ∞ (fun x => ∫ y in a..b, h (x, y)) s ∧
      ∀ x ∈ s, ∀ v : E, fderiv ℝ (fun x => ∫ y in a..b, h (x, y)) x v =
        ∫ y in a..b, fderiv ℝ (fun x => h (x, y)) x v := by
  have hlocal (x : E) (hx : x ∈ s) : ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ContDiffOn ℝ ∞ (fun x => ∫ y in a..b, h (x, y)) U ∧
      ∀ v : E, fderiv ℝ (fun x => ∫ y in a..b, h (x, y)) x v =
        ∫ y in a..b, fderiv ℝ (fun x => h (x, y)) x v := by
    obtain ⟨U, T, hU, hT, hxU, hIT, hUT⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hΩ
        ((prod_mono (singleton_subset_iff.mpr hx) Subset.rfl).trans hsub)
    have he := contDiffOn_intervalIntegral_with_fderiv hU hT hab hIT (hh.mono hUT)
    exact ⟨U, hU, hxU (mem_singleton x), he.1, he.2 x (hxU (mem_singleton x))⟩
  refine ⟨hs.contDiffOn_iff.mpr fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨U, hU, hxU, hF, _⟩ := hlocal x hx
    exact hF.contDiffAt (hU.mem_nhds hxU)
  · obtain ⟨_, _, _, _, hF⟩ := hlocal x hx
    exact hF

end Langlands.Analysis
