import Langlands.Geometry.Manifold.LinearLieGroup.ConjugationPushforward
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Smooth inverses for linear Lie group coordinates -/

noncomputable section

open Set Filter Topology Langlands.QuotientIntegration NormedSpace
open scoped Manifold ContDiff

namespace Langlands.LinearLieGroup.IsExpLieAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A] {G : Subgroup Aˣ} {L : Submodule ℝ A} {d : ℕ}
  (h : IsExpLieAlgebra G L)

/-- A smooth parametrization with nonzero left Jacobian has a local inverse smooth at
its base point in the exponential charts. -/
theorem exists_smoothInverse_of_leftJacobian (b : Module.Basis (Fin d) ℝ L)
    {f : (Fin d → ℝ) → G} {v : Fin d → ℝ}
    (hf : ContDiff ℝ ∞ (fun w => ((f w : Aˣ) : A)))
    (hdet : (leftJacobian b f v).det ≠ 0) :
    letI := h.chartedSpace
    ∃ e : OpenPartialHomeomorph (Fin d → ℝ) G, v ∈ e.source ∧ EqOn e f e.source ∧
      ContMDiffAt 𝓘(ℝ, L) 𝓘(ℝ, Fin d → ℝ) ∞ e.symm (f v) := by
  let := h.chartedSpace
  have := h.isManifold (∞ : WithTop ℕ∞)
  obtain ⟨e, hv, he⟩ :=
    h.exists_openPartialHomeomorph_of_det_ne_zero b (hf.of_le (by norm_num)) hdet
  let g := f v
  let c := h.chart g
  let B : L ≃ₜ (Fin d → ℝ) := b.equivFun.toContinuousLinearEquiv.toHomeomorph
  let E := (e.trans c).trans B.toOpenPartialHomeomorph
  have hvg : e v = g := he hv
  have hg : g ∈ c.source := mem_chart_source L g
  have hvE : v ∈ E.source :=
    ⟨⟨hv, show e v ∈ c.source by rw [hvg]; exact hg⟩, mem_univ _⟩
  let a : A := (((g⁻¹ : G) : Aˣ) : A)
  let log := (expPartialHomeomorph A).symm
  let F : (Fin d → ℝ) → (Fin d → ℝ) :=
    fun w => b.equivFun (subspaceProj L (log (a * ((f w : Aˣ) : A))))
  have heF : E =ᶠ[𝓝 v] F := by
    filter_upwards [E.open_source.mem_nhds hvE] with w hw
    change B (c (e w)) = F w
    rw [he hw.1.1]
    rfl
  have ha : a * ((f v : Aˣ) : A) = 1 := by
    change (((g⁻¹ * g : G) : Aˣ) : A) = 1
    rw [inv_mul_cancel, Subgroup.coe_one, Units.val_one]
  have hmul := ((hf.differentiable (by simp) v).hasFDerivAt).const_mul a
  have hlogD : HasFDerivAt log (1 : A →L[ℝ] A) (a * ((f v : Aˣ) : A)) := by
    rw [ha]
    exact hasFDerivAt_expSymm_one
  have hF : HasFDerivAt F (leftJacobian b f v) v := by
    refine ((b.equivFun.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (subspaceProj L)).hasFDerivAt.comp v (hlogD.comp v hmul)).congr_fderiv ?_
    ext w
    rfl
  have hlog : ContDiffAt ℝ ∞ log (a * ((f v : Aˣ) : A)) := by
    rw [ha]
    exact (contDiffOn_expPartialHomeomorph_symm A).contDiffAt
      ((expPartialHomeomorph A).open_target.mem_nhds (one_mem_expPartialHomeomorph_target A))
  have hFc : ContDiffAt ℝ ∞ F v :=
    (b.equivFun.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (subspaceProj L)).contDiff.contDiffAt.comp v
      (hlog.comp v (contDiffAt_const.mul hf.contDiffAt))
  have hEt : E v ∈ E.target := E.map_source hvE
  let D := (leftJacobian b f v).toContinuousLinearEquivOfDetNeZero hdet
  have hED : HasFDerivAt E (D : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) v := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hF.congr_of_eventuallyEq heF
  have hEsm : ContDiffAt ℝ ∞ E.symm (E v) := by
    apply E.contDiffAt_symm hEt
    · rwa [E.left_inv hvE]
    · rw [E.left_inv hvE]
      exact hFc.congr_of_eventuallyEq heF
  have hc : ContMDiffOn 𝓘(ℝ, L) 𝓘(ℝ, L) ∞ c c.source := contMDiffOn_chart (x := g)
  have hB : ContMDiffAt 𝓘(ℝ, L) 𝓘(ℝ, Fin d → ℝ) ∞ (fun x : G => B (c x)) g :=
    b.equivFun.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp_contMDiffAt
      (hc.contMDiffAt (c.open_source.mem_nhds hg))
  have hEg : E v = B (c g) := congrArg (fun x => B (c x)) hvg
  have hInv : ContDiffAt ℝ ∞ E.symm (B (c g)) := by rwa [← hEg]
  refine ⟨e, hv, he, ?_⟩
  change ContMDiffAt 𝓘(ℝ, L) 𝓘(ℝ, Fin d → ℝ) ∞ e.symm g
  refine (hInv.contMDiffAt.comp g hB).congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hg] with x hx
  change e.symm x = E.symm (B (c x))
  change e.symm x = e.symm (c.symm (B.symm (B (c x))))
  rw [B.symm_apply_apply, c.left_inv hx]

/-- At a point with nonzero Weyl denominator, the conjugation map has a local right
inverse through the given point of `H \ G × H`. Its second coordinate is smooth as
a map into the ambient algebra. -/
theorem exists_conjOrbitMap_branch (b : Module.Basis (Fin d) ℝ L)
    {H : Subgroup G} {W : Submodule ℝ L} {p : L →ₗ[ℝ] L}
    (hpW : ∀ X, p X ∈ W) (hWp : ∀ X ∈ W, p X = X)
    (hH : h.IsAbelianLieSubgroup H W) (g₀ : G) (u₀ : H)
    (hu₀ : h.weylDenominator W (u₀ : G) ≠ 0) :
    letI := h.chartedSpace
    let g := g₀⁻¹ * (u₀ : G) * g₀
    ∃ s : G → LeftQuotient H × H,
      s g = (leftQuotientMap H g₀, u₀) ∧ ContinuousAt s g ∧
      (∀ᶠ x in 𝓝 g, conjOrbitMap H hH.mul_comm (s x) = x) ∧
      ContMDiffAt 𝓘(ℝ, L) 𝓘(ℝ, A) ∞ (fun x => ((((s x).2 : G) : Aˣ) : A)) g := by
  let := h.chartedSpace
  have := h.lieGroup (∞ : WithTop ℕ∞)
  let g := g₀⁻¹ * (u₀ : G) * g₀
  let Ψ := h.conjugationChart b p (u₀ : G)
  have hΨ0 : Ψ 0 = (u₀ : G) := by
    simp [Ψ, conjugationChart, h.expG_zero]
  have hdet : (leftJacobian b Ψ 0).det ≠ 0 := by
    rw [h.det_leftJacobian_conjugationChart_eq b hpW hWp hH, map_zero, h.expG_zero, mul_one]
    exact mul_ne_zero hu₀ (h.det_leftJacobian_translationChart_zero b (fun X => hWp _ (hpW X)))
  obtain ⟨e, h0, he, hsm⟩ :=
    h.exists_smoothInverse_of_leftJacobian b (h.contDiff_val_conjugationChart b p (u₀ : G)) hdet
  change EqOn e Ψ e.source at he
  let a : G → G := fun x => g₀ * x * g₀⁻¹
  have ha : a g = Ψ 0 := by rw [hΨ0]; dsimp [a, g]; group
  have hsa : ContMDiff 𝓘(ℝ, L) 𝓘(ℝ, L) ∞ a :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  let v : G → Fin d → ℝ := e.symm ∘ a
  have hv : ContMDiffAt 𝓘(ℝ, L) 𝓘(ℝ, Fin d → ℝ) ∞ v g := by
    apply ContMDiffAt.comp g _ hsa.contMDiffAt
    rwa [ha]
  have hv0 : v g = 0 := by
    change e.symm (a g) = 0
    rw [ha, ← he h0, e.left_inv h0]
  have hae : a g ∈ e.target := by rw [ha, ← he h0]; exact e.map_source h0
  let C := h.orbitChart b hpW hH g₀ u₀
  refine ⟨C ∘ v, ?_, (h.continuous_orbitChart b hpW hH g₀ u₀).continuousAt.comp hv.continuousAt,
    ?_, ?_⟩
  · change C (v g) = _
    rw [hv0]
    refine Prod.ext ?_ ?_
    · show leftQuotientMap H (h.expG (-sliceX b p 0) * g₀) = leftQuotientMap H g₀
      rw [map_zero, neg_zero, h.expG_zero, one_mul]
    · show u₀ * ⟨h.expG (sliceY b p 0), _⟩ = u₀
      refine mul_eq_left.2 (Subtype.ext ?_)
      show h.expG (sliceY b p 0) = 1
      rw [map_zero, h.expG_zero]
  · filter_upwards [hsa.continuous.continuousAt.eventually_mem (e.open_target.mem_nhds hae)] with x hx
    change a x ∈ e.target at hx
    change conjOrbitMap H hH.mul_comm (C (v x)) = x
    rw [h.conjOrbitMap_orbitChart b hpW hH]
    change g₀⁻¹ * Ψ (e.symm (a x)) * g₀ = x
    rw [← he (e.map_target hx)]
    rw [e.right_inv hx]
    dsimp [a]
    group
  · have hs : ContDiff ℝ ∞
        (fun w : Fin d → ℝ => ((((C w).2 : G) : Aˣ) : A)) :=
      contDiff_const.mul ((contDiff_exp A).comp (ambientCLM (sliceY b p)).contDiff)
    exact hs.contDiffAt.comp_contMDiffAt hv

end Langlands.LinearLieGroup.IsExpLieAlgebra
