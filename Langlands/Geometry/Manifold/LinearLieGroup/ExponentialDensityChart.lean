import Langlands.Geometry.Manifold.LinearLieGroup.NormalizedExponentialDensity
import Langlands.Geometry.Manifold.LinearLieGroup.ConjugationPushforward

/-!
# Haar density in a chart with the exponential derivative

In coordinates from a fixed basis, a smooth group-valued map with the same
value and derivative as the exponential has the same limit for shrinking boxes.
-/

open Set Metric MeasureTheory MeasureTheory.Measure Filter NormedSpace
open scoped Topology ContDiff

namespace Langlands.LinearLieGroup

noncomputable section

set_option autoImplicit false

/-- The real mass of a coordinate box image divided by the volume of the
coordinate box. -/
def normalizedChartBoxMass {M : Type*} [MeasurableSpace M] {d : ℕ}
    (μ : Measure M) (Ψ : (Fin d → ℝ) → M) (ε : ℝ) : ℝ :=
  μ.real (Ψ '' ball (0 : Fin d → ℝ) ε) / (2 * ε) ^ d

namespace IsExpLieAlgebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
  {d : ℕ}

local notation "X" => (Fin d → ℝ)
local notation "val" => fun g : G => ((g : 𝔸ˣ) : 𝔸)

/-- A `C¹` chart at the identity with the exponential derivative in a
basis has the prescribed exponential Haar density in that basis. -/
theorem tendsto_normalizedChartBoxMass_of_hasExponentialDensity
    {B : LinearMap.BilinForm ℝ 𝔤} {c : ℝ} (hμ : h.HasExponentialDensity μ B c)
    (b : Module.Basis (Fin d) ℝ 𝔤) {Ψ : X → G} (hΨ0 : Ψ 0 = 1)
    (hΨ : ContDiff ℝ 1 ((val) ∘ Ψ))
    (hD : HasFDerivAt ((val) ∘ Ψ)
      (𝔤.subtypeL.comp (b.equivFun.symm.toContinuousLinearEquiv : X →L[ℝ] 𝔤)) 0) :
    Tendsto (normalizedChartBoxMass μ Ψ) (𝓝[>] 0)
      (𝓝 (c * Real.sqrt |(LinearMap.BilinForm.toMatrix b B).det|)) := by
  let e : X ≃L[ℝ] 𝔤 := b.equivFun.symm.toContinuousLinearEquiv
  let L : X →L[ℝ] 𝔸 := 𝔤.subtypeL.comp (e : X →L[ℝ] 𝔤)
  obtain ⟨κ, hκpos, hκ⟩ := h.exists_isChartDensity_leftJacobian μ b
  have hlim (F : X → G) (hF0 : F 0 = 1) (hF : ContDiff ℝ 1 ((val) ∘ F))
      (hFd : HasFDerivAt ((val) ∘ F) L 0) :
      Tendsto (normalizedChartBoxMass μ F) (𝓝[>] 0) (𝓝 κ) := by
    let P : 𝔸 →L[ℝ] X := (e.symm : 𝔤 →L[ℝ] X).comp (subspaceProj 𝔤)
    let V : X → X := P ∘ (val) ∘ F
    let idX := ContinuousLinearEquiv.refl ℝ X
    have hPL : P.comp L = (idX : X →L[ℝ] X) := by
      ext x : 1
      change e.symm (subspaceProj 𝔤 ((e x : 𝔤) : 𝔸)) = x
      rw [subspaceProj_coe, e.symm_apply_apply]
    have hV : ContDiffAt ℝ 1 V 0 := (P.contDiff.comp hF).contDiffAt
    have hVd : HasFDerivAt V (idX : X →L[ℝ] X) 0 := by
      rw [← hPL]
      exact P.hasFDerivAt.comp 0 hFd
    let W := hV.toOpenPartialHomeomorph V hVd one_ne_zero
    have hW0 : (0 : X) ∈ W.source :=
      hV.mem_toOpenPartialHomeomorph_source hVd one_ne_zero
    have hWinj : InjOn F W.source :=
      fun x hx y hy heq => W.injOn hx hy (congrArg (fun g : G => P ((val) g)) heq)
    obtain ⟨U, _, hU, hU0, hd⟩ := hκ F univ isOpen_univ hF.contDiffOn 0 (mem_univ 0)
    let ρ : X → ℝ := fun x => κ * |(leftJacobian b F x).det|
    have hρ : Continuous ρ := continuous_const.mul (continuous_det_leftJacobian b hF).abs
    have hJ : (leftJacobian b F 0).det = 1 := by
      rw [← LinearMap.det_id (A := ℝ) (M := 𝔤)]
      apply det_leftJacobian_of_eq
      intro x
      rw [leftDeriv_apply]
      change (((((F 0)⁻¹ : G) : 𝔸ˣ) : 𝔸) * fderiv ℝ ((val) ∘ F) 0 x) = _
      rw [hFd.fderiv, hF0]
      simp [L, e]
    have hρ0 : ρ 0 = κ := by simp [ρ, hJ]
    obtain ⟨r, hr, hrsub⟩ :=
      Metric.mem_nhds_iff.mp ((hU.inter W.open_source).mem_nhds ⟨hU0, hW0⟩)
    rw [← hρ0]
    refine (tendsto_average_ball_zero_fin d hr hρ.continuousOn).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
    have hsub := (ball_subset_ball hε.2.le).trans hrsub
    unfold normalizedChartBoxMass
    rw [measureReal_def, hd _ (hsub.trans inter_subset_left) measurableSet_ball
      (hWinj.mono (hsub.trans inter_subset_right))]
    congr 1
    exact integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => mul_nonneg hκpos.le (abs_nonneg _))
      hρ.aestronglyMeasurable
  let E : X → G := h.expG ∘ b.equivFun.symm
  have hE0 : E 0 = 1 := by simp [E]
  have hE : ContDiff ℝ 1 ((val) ∘ E) := (contDiff_exp 𝔸).comp L.contDiff
  have hDE : HasFDerivAt ((val) ∘ E) L 0 := by
    have hd : HasFDerivAt (exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) (L 0) := by
      rw [map_zero]
      exact hasFDerivAt_exp_zero
    change HasFDerivAt (exp ∘ L) L 0
    simpa only [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] using
      hd.comp 0 L.hasFDerivAt
  have hκeq := tendsto_nhds_unique (hlim E hE0 hE hDE)
    (HasExponentialDensity.tendsto_basis h hμ b)
  rw [← hκeq]
  exact hlim Ψ hΨ0 hΨ hD

end IsExpLieAlgebra

end

end Langlands.LinearLieGroup
