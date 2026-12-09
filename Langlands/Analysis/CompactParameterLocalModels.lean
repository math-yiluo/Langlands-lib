import Langlands.Analysis.CompactParameterSmoothness

/-! # Smooth compact families from local parameter models -/

noncomputable section
universe u v w z
open scoped Topology ContDiff
open Set Filter
set_option autoImplicit false

namespace Langlands.Analysis

variable {X : Type u} [TopologicalSpace X] [CompactSpace X]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type z} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Around each point of the compact parameter space, the evaluations of a
family have a jointly differentiable model in an auxiliary normed space. -/
def HasCompactParameterLocalModels {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (m : WithTop ℕ∞) (f : E → C(X, G)) (s : Set E) : Prop :=
  ∀ a : X, ∃ U ∈ 𝓝 a, ∃ j : C(X, H), ∃ t : Set H, IsOpen t ∧
    MapsTo j U t ∧ ∃ h : E × H → G, ContDiffOn ℝ m h (s ×ˢ t) ∧
      ∀ y ∈ s, ∀ b ∈ U, f y b = h (y, j b)

omit [CompactSpace X] in
private theorem continuousOn_compactFamily_of_localModels
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {s : Set E}
    {m : WithTop ℕ∞} {f : E → C(X, G)}
    (hf : HasCompactParameterLocalModels (H := H) m f s) : ContinuousOn f s := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply ContinuousMap.continuous_of_continuous_uncurry
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨U, hU, j, t, _, hj, h, hh, heq⟩ := hf p.2
  let F : s × X → E × H := fun q => (q.1.val, j q.2)
  have hF : Continuous F :=
    (continuous_subtype_val.comp continuous_fst).prodMk (j.continuous.comp continuous_snd)
  have hnear : ∀ᶠ q : s × X in 𝓝 p, q.2 ∈ U := continuous_snd.continuousAt.preimage_mem_nhds hU
  have hwithin : Tendsto F (𝓝 p) (𝓝[s ×ˢ t] (F p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hF.continuousAt, hnear.mono fun q hq => ⟨q.1.property, hj hq⟩⟩
  have hcont : ContinuousAt (fun q : s × X => h (F q)) p :=
    (hh.continuousOn (F p) ⟨p.1.property, hj (mem_of_mem_nhds hU)⟩).tendsto.comp hwithin
  exact hcont.congr (hnear.mono fun q hq => (heq q.1 q.1.property q.2 hq).symm)

private theorem contDiffOn_compactFamily_of_localModels_aux
    {G : Type (max v w)} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s : Set E} (hs : IsOpen s) {m : ℕ} {f : E → C(X, G)}
    (hf : HasCompactParameterLocalModels (H := H) m f s) : ContDiffOn ℝ m f s := by
  classical
  induction m generalizing G with
  | zero =>
    exact contDiffOn_zero.mpr (continuousOn_compactFamily_of_localModels hf)
  | succ m ih =>
    let d (y : E) (a : X) := fderiv ℝ (fun z => f z a) y
    have hmodel (a : X) :
        ∃ U ∈ 𝓝 a, ∃ j : C(X, H), ∃ t : Set H, IsOpen t ∧ MapsTo j U t ∧
          ∃ h : E × H → E →L[ℝ] G, ContDiffOn ℝ m h (s ×ˢ t) ∧
            ∀ y ∈ s, ∀ b ∈ U, HasFDerivAt (fun z => f z b) (h (y, j b)) y := by
      obtain ⟨U, hU, j, t, ht, hj, h, hh, heq⟩ := hf a
      let D (p : E × H) := (fderiv ℝ h p).comp (ContinuousLinearMap.inl ℝ E H)
      refine ⟨U, hU, j, t, ht, hj, D,
        (hh.fderiv_of_isOpen (hs.prod ht) (by simp)).clm_comp contDiffOn_const, ?_⟩
      intro y hy b hb
      have hhy := ((hh.differentiableOn (by simp) (y, j b) ⟨hy, hj hb⟩).differentiableAt
        ((hs.prod ht).mem_nhds ⟨hy, hj hb⟩)).hasFDerivAt
      have hpartial : HasFDerivAt (fun z => h (z, j b)) (D (y, j b)) y := by
        simpa only [D, Function.comp_def] using hhy.comp y
          ((hasFDerivAt_id y).prodMk (hasFDerivAt_const (j b) y))
      apply hpartial.congr_of_eventuallyEq
      filter_upwards [hs.mem_nhds hy] with z hz
      exact heq z hz b hb
    have hdcont (y : E) (hy : y ∈ s) : Continuous (d y) := by
      rw [continuous_iff_continuousAt]
      intro a
      obtain ⟨U, hU, j, t, _, hj, h, hh, heq⟩ := hmodel a
      have hnear : ∀ᶠ b in 𝓝 a, b ∈ U := hU
      have hwithin : Tendsto (fun b => (y, j b)) (𝓝 a) (𝓝[s ×ˢ t] (y, j a)) :=
        tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.prodMk j.continuous).continuousAt,
          hnear.mono fun b hb => ⟨hy, hj hb⟩⟩
      have hcont : ContinuousAt (fun b => h (y, j b)) a :=
        (hh.continuousOn (y, j a) ⟨hy, hj (mem_of_mem_nhds hU)⟩).tendsto.comp hwithin
      exact hcont.congr (hnear.mono fun b hb => (heq y hy b hb).fderiv.symm)
    let D (y : E) : C(X, E →L[ℝ] G) := if hy : y ∈ s then ⟨d y, hdcont y hy⟩ else 0
    have hDeq (y : E) (hy : y ∈ s) (a : X) : D y a = d y a := by
      simp [D, hy]
    have hD : ContDiffOn ℝ m D s := by
      apply ih
      intro a
      obtain ⟨U, hU, j, t, ht, hj, h, hh, heq⟩ := hmodel a
      exact ⟨U, hU, j, t, ht, hj, h, hh, fun y hy b hb =>
        (hDeq y hy b).trans (heq y hy b hb).fderiv⟩
    have hfull (y : E) (hy : y ∈ s) : HasFDerivAt f (compactFamilyOperator X E G (D y)) y := by
      apply hasFDerivAt_compactFamily hs hy hD.continuousOn
      intro z hz a
      obtain ⟨U, hU, j, t, ht, hj, h, hh, heq⟩ := hmodel a
      have hpoint := heq z hz a (mem_of_mem_nhds hU)
      rw [hDeq z hz a]
      change HasFDerivAt _ (fderiv ℝ (fun y => f y a) z) z
      rw [hpoint.fderiv]
      exact hpoint
    simp only [Nat.cast_add, Nat.cast_one]
    apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      (𝕜 := ℝ) (n := (m : WithTop ℕ∞)) hs.uniqueDiffOn).2
    refine ⟨by simp, fun y => compactFamilyOperator X E G (D y), ?_,
      fun y hy => (hfull y hy).hasFDerivWithinAt⟩
    change ContDiffOn ℝ m (compactFamilyOperatorCLM X E G ∘ D) s
    exact (compactFamilyOperatorCLM X E G).contDiff.comp_contDiffOn hD

/-- Smooth local joint models imply smoothness with values in continuous
functions on a compact space equipped with the supremum norm. -/
theorem contDiffOn_infty_compactFamily_of_localModels
    {G : Type w} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s : Set E} (hs : IsOpen s) {f : E → C(X, G)}
    (hf : HasCompactParameterLocalModels (H := H) ∞ f s) :
    ContDiffOn ℝ ∞ f s := by
  let e : G ≃L[ℝ] ULift.{v} G := ContinuousLinearEquiv.ulift.symm
  let L := ContinuousLinearMap.compLeftContinuous ℝ X e.toContinuousLinearMap
  have hL : ContDiffOn ℝ ∞ (fun y => L (f y)) s := by
    rw [contDiffOn_infty]
    intro m
    apply contDiffOn_compactFamily_of_localModels_aux (H := H) (G := ULift.{v} G)
      (f := fun y => L (f y)) hs
    intro a
    obtain ⟨U, hU, j, t, ht, hj, h, hh, heq⟩ := hf a
    exact ⟨U, hU, j, t, ht, hj, e ∘ h, e.contDiff.comp_contDiffOn (hh.of_le (by simp)),
      fun y hy b hb => congrArg e (heq y hy b hb)⟩
  have hdown := (ContinuousLinearMap.compLeftContinuous ℝ X
    e.symm.toContinuousLinearMap).contDiff.comp_contDiffOn hL
  convert hdown using 1
  ext y a
  exact (e.symm_apply_apply (f y a)).symm

end Langlands.Analysis
