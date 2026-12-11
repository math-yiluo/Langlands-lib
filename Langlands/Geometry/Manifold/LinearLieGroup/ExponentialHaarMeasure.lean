import Langlands.Geometry.Manifold.LinearLieGroup.ProductHaarMeasure
import Langlands.Geometry.Manifold.LinearLieGroup.ExponentialBoxAverage
import Mathlib.MeasureTheory.Function.Jacobian

/-! # The Haar density in exponential coordinates at the identity -/

noncomputable section

open Set Metric MeasureTheory MeasureTheory.Measure Filter
open scoped Manifold ContDiff Topology ENNReal

set_option autoImplicit false

namespace Langlands.LinearLieGroup.IsExpLieAlgebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

variable {d : ℕ}

local notation "X" => (Fin d → ℝ)

/-- The two exponential charts have the same Haar density at the origin.
Changing basis in the single exponential chart multiplies the density
by the absolute determinant of the change of coordinates. -/
def ExponentialHaarVolumeLimitsStatement (b : Module.Basis (Fin d) ℝ 𝔤) : Prop :=
  have := ‹IsHaarMeasure μ›;
  have := ‹BorelSpace G›;
  have := ‹FiniteDimensional ℝ 𝔸›;
  ∃ k : ℝ, 0 < k ∧
    Tendsto (fun ε : ℝ =>
      μ.real (h.prodExp (⇑b) '' ball (0 : X) ε) / (2 * ε) ^ d)
      (𝓝[>] 0) (𝓝 k) ∧
    ∀ b' : Module.Basis (Fin d) ℝ 𝔤,
      Tendsto (fun ε : ℝ =>
        μ.real ((h.expG ∘ b'.equivFun.symm) '' ball (0 : X) ε) / (2 * ε) ^ d)
        (𝓝[>] 0) (𝓝 (k * |(b'.equivFun.symm.trans b.equivFun).toLinearMap.det|))

theorem exists_expHaarVolumeLimits (b : Module.Basis (Fin d) ℝ 𝔤) :
    ExponentialHaarVolumeLimitsStatement h μ b := by
  obtain ⟨r, ρ, hr, hρ, hρpos, hmeasure⟩ := h.exists_prodExp_measure_real μ b
  have hproduct : Tendsto (fun ε : ℝ =>
      μ.real (h.prodExp (⇑b) '' ball (0 : X) ε) / (2 * ε) ^ d)
      (𝓝[>] 0) (𝓝 (ρ 0)) := by
    refine (tendsto_average_ball_zero_fin d hr hρ.continuous.continuousOn).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
    rw [(hmeasure _ isOpen_ball (ball_subset_ball hε.2.le)).2]
  let e₀ := ContinuousLinearEquiv.refl ℝ X
  let F : OpenPartialHomeomorph X X :=
    (contDiffAt_prodExpCoord_zero b).toOpenPartialHomeomorph (prodExpCoord b)
      (f' := e₀) (hasFDerivAt_prodExpCoord_zero b) (by simp)
  have hF0 : F (0 : X) = 0 := prodExpCoord_zero b
  have h0S : (0 : X) ∈ F.source :=
    (contDiffAt_prodExpCoord_zero b).mem_toOpenPartialHomeomorph_source
      (hasFDerivAt_prodExpCoord_zero b) (by simp)
  have h0T : (0 : X) ∈ F.target := hF0 ▸ F.map_source h0S
  have hF0inv : F.symm (0 : X) = 0 :=
    (congrArg (F.symm : X → X) hF0.symm).trans (F.left_inv h0S)
  have hFd : HasFDerivAt F (e₀ : X →L[ℝ] X) (F.symm 0) := by
    rw [hF0inv]
    exact hasFDerivAt_prodExpCoord_zero b
  have hFsmooth : ContDiffAt ℝ ∞ F (F.symm 0) := by
    rw [hF0inv]
    exact contDiffAt_prodExpCoord_zero b
  have hFd' := F.hasFDerivAt_symm h0T hFd
  have hFs' := F.contDiffAt_symm h0T hFd hFsmooth
  refine ⟨ρ 0, hρpos 0 (mem_ball_self hr), hproduct, fun b' => ?_⟩
  let e : X ≃L[ℝ] X := (b'.equivFun.symm.trans b.equivFun).toContinuousLinearEquiv
  let z : X → X := F.symm ∘ e
  let y : X → 𝔤 := b'.equivFun.symm
  have he0 : e (0 : X) = 0 := map_zero e
  have hy0 : y (0 : X) = 0 := map_zero b'.equivFun.symm
  have hz0 : z (0 : X) = 0 := by simp [z, he0, hF0inv]
  have hzd : HasFDerivAt z (e : X →L[ℝ] X) 0 := by
    have hd : HasFDerivAt F.symm (e₀.symm : X →L[ℝ] X) (e 0) := he0.symm ▸ hFd'
    simpa [e₀, z] using hd.comp (0 : X) (e : X →L[ℝ] X).hasFDerivAt
  have hzsm : ContDiffAt ℝ ∞ z 0 := by
    have hF : ContDiffAt ℝ ∞ F.symm (e 0) := he0.symm ▸ hFs'
    exact hF.comp (0 : X) e.contDiff.contDiffAt
  obtain ⟨U, hU, hDiff⟩ := hzsm.contDiffOn (m := 1) (by simp) (by simp)
  have htarget : ∀ᶠ x in 𝓝 (0 : X), e x ∈ F.target :=
    e.continuous.continuousAt.eventually_mem (F.open_target.mem_nhds (he0.symm ▸ h0T))
  have hcoord : ∀ᶠ x in 𝓝 (0 : X), z x ∈ ball (0 : X) r :=
    hzd.continuousAt.eventually_mem (isOpen_ball.mem_nhds (hz0.symm ▸ mem_ball_self hr))
  have hnear : ∀ᶠ x in 𝓝 (0 : X), (y x : 𝔸) ∈ h.nhd := by
    have hy : Continuous (fun x : X => (y x : 𝔸)) :=
      continuous_subtype_val.comp b'.equivFun.symm.toContinuousLinearEquiv.continuous
    apply hy.continuousAt.eventually_mem (h.isOpen_nhd.mem_nhds _)
    rw [hy0]
    exact h.zero_mem_nhd
  have hprod : ∀ᶠ x in 𝓝 (0 : X),
      prodExpVal (fun i => (b i : 𝔸)) (z x) ∈ h.nhdOne := by
    have hp := (contDiff_prodExpVal (fun i => (b i : 𝔸))).continuous.continuousAt.comp hzd.continuousAt
    apply hp.eventually_mem (h.isOpen_nhdOne.mem_nhds _)
    rw [Function.comp_apply, hz0, prodExpVal_zero]
    exact h.one_mem_nhdOne
  obtain ⟨s, hs, hsmall⟩ := Metric.mem_nhds_iff.mp
    (htarget.and (hcoord.and (hnear.and (hprod.and (show ∀ᶠ x in 𝓝 (0 : X), x ∈ U from hU)))))
  have ht (x : X) (hx : x ∈ ball (0 : X) s) : e x ∈ F.target := (hsmall hx).1
  have hzr (x : X) (hx : x ∈ ball (0 : X) s) : z x ∈ ball (0 : X) r := (hsmall hx).2.1
  have hzDiff : ContDiffOn ℝ 1 z (ball (0 : X) s) :=
    hDiff.mono fun _ hx => (hsmall hx).2.2.2.2
  have htransition (x : X) (hx : x ∈ ball (0 : X) s) :
      h.prodExp (⇑b) (z x) = h.expG (y x) := by
    let g := h.expG (y x)
    have hyx : (y x : 𝔸) ∈ h.nhd := (hsmall hx).2.2.1
    have hg : ((g : 𝔸ˣ) : 𝔸) ∈ h.nhdOne := h.exp_mem_nhdOne hyx
    have hgx : logCoord b ((g : 𝔸ˣ) : 𝔸) = e x := by
      change b.equivFun.toContinuousLinearEquiv
        (subspaceProj 𝔤 ((expPartialHomeomorph 𝔸).symm (NormedSpace.exp (y x : 𝔸)))) = e x
      rw [h.symm_exp hyx, subspaceProj_coe]
      rfl
    have hj : ∀ w ∈ ({e x} : Set X), prodExpCoord b (F.symm w) = w := by
      intro w hw
      rw [mem_singleton_iff.mp hw]
      exact F.right_inv (ht x hx)
    have hn : ∀ w ∈ ({e x} : Set X), prodExpVal (fun i => (b i : 𝔸)) (F.symm w) ∈ h.nhdOne := by
      intro w hw
      rw [mem_singleton_iff.mp hw]
      exact (hsmall hx).2.2.2.1
    have hmem : logCoord b ((g : 𝔸ˣ) : 𝔸) ∈ ({e x} : Set X) := by simp [hgx]
    simpa only [hgx, g, z, Function.comp_apply] using h.prodExp_coord_eq b hj hn hg hmem
  let density : X → ℝ := fun x => |(fderiv ℝ z x).det| * ρ (z x)
  have hdensity : ContinuousOn density (ball (0 : X) s) :=
    ((ContinuousLinearMap.continuous_det.comp_continuousOn
      (hzDiff.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)).abs).mul
      (hρ.continuous.comp_continuousOn hzDiff.continuousOn)
  have hval0 : density 0 = ρ 0 * |(b'.equivFun.symm.trans b.equivFun).toLinearMap.det| := by
    rw [show density 0 = |(fderiv ℝ z 0).det| * ρ (z 0) from rfl, hzd.fderiv, hz0, mul_comm]
    rfl
  rw [← hval0]
  refine (tendsto_average_ball_zero_fin d hs hdensity).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hs] with ε hε
  let B := ball (0 : X) ε
  let S := z '' B
  have hBs : B ⊆ ball (0 : X) s := ball_subset_ball hε.2.le
  have hS : S ⊆ ball (0 : X) r := by
    rintro _ ⟨x, hx, rfl⟩
    exact hzr x (hBs hx)
  have heB : e '' B ⊆ F.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact ht x (hBs hx)
  have hSo : IsOpen S := by
    change IsOpen ((fun x : X => F.symm (e x)) '' B)
    rw [← image_image (F.symm : X → X) (e : X → X) B]
    exact F.isOpen_image_symm_of_subset_target (e.toHomeomorph.isOpenMap B isOpen_ball) heB
  have hzInj : InjOn z B := by
    intro x hx x' hx' heq
    apply e.injective
    exact F.symm.injOn (ht x (hBs hx)) (ht x' (hBs hx')) heq
  have hEq : (h.expG ∘ b'.equivFun.symm) '' B = h.prodExp (⇑b) '' S := by
    change (h.expG ∘ y) '' B = _
    rw [← image_comp]
    exact (show EqOn (h.expG ∘ y) (h.prodExp (⇑b) ∘ z) B from
      fun x hx => (htransition x (hBs hx)).symm).image_eq
  change ((∫ x in B, density x) / (2 * ε) ^ d) =
    μ.real ((h.expG ∘ b'.equivFun.symm) '' B) / (2 * ε) ^ d
  rw [hEq, (hmeasure S hSo hS).2]
  congr 1
  symm
  exact integral_image_eq_integral_abs_det_fderiv_smul volume
    measurableSet_ball (fun x hx =>
      ((hzDiff.differentiableOn (by simp) x (hBs hx)).differentiableAt
        (isOpen_ball.mem_nhds (hBs hx))).hasFDerivAt.hasFDerivWithinAt) hzInj ρ

/-- In the single exponential chart, the limit of Haar mass divided by
coordinate volume is positive. Its change between two bases is the
absolute determinant of the change of coordinates. -/
theorem exists_expHaarVolumeLimit (b : Module.Basis (Fin d) ℝ 𝔤) :
    ∃ k : ℝ, 0 < k ∧ ∀ b' : Module.Basis (Fin d) ℝ 𝔤,
      Tendsto (fun ε : ℝ =>
        μ.real ((h.expG ∘ b'.equivFun.symm) '' ball (0 : X) ε) / (2 * ε) ^ d)
        (𝓝[>] 0) (𝓝 (k * |(b'.equivFun.symm.trans b.equivFun).toLinearMap.det|)) := by
  obtain ⟨k, hk, _, hlim⟩ := h.exists_expHaarVolumeLimits μ b
  exact ⟨k, hk, hlim⟩

/-- In a fixed basis the single and ordered exponential boxes have the same
normalized mass limit. -/
theorem tendsto_prodExp_volume_of_tendsto_exp (b : Module.Basis (Fin d) ℝ 𝔤) {c : ℝ}
    (hc : Tendsto (fun ε : ℝ =>
      μ.real ((h.expG ∘ b.equivFun.symm) '' ball (0 : X) ε) / (2 * ε) ^ d)
      (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun ε : ℝ =>
      μ.real (h.prodExp (⇑b) '' ball (0 : X) ε) / (2 * ε) ^ d)
      (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨k, _, hproduct, hsingle⟩ := h.exists_expHaarVolumeLimits μ b
  have he : b.equivFun.symm.trans b.equivFun = LinearEquiv.refl ℝ X := by
    ext t
    simp
  have hk := hsingle b
  rw [he, LinearEquiv.refl_toLinearMap, LinearMap.det_id, abs_one, mul_one] at hk
  rwa [tendsto_nhds_unique hk hc] at hproduct

end Langlands.LinearLieGroup.IsExpLieAlgebra
