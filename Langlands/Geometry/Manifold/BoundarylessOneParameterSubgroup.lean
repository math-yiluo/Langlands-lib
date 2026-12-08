/-
The smoothness proof for the left-invariant vector field is adapted from
`contMDiff_mulInvariantVectorField` in `Mathlib/Geometry/Manifold/GroupLieAlgebra.lean`,
Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679
(https://github.com/leanprover-community/mathlib4). Its header reads:

  Copyright (c) 2024 Sébastien Gouëzel. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Sébastien Gouëzel

Mathlib's Apache-2.0 license is retained at `licenses/Mathlib/LICENSE`.
Modified in Langlands-lib, 7 December 2026: the tangent-map argument gives smoothness
order `∞` for real Lie groups of order `∞` in an arbitrary model with corners.
The integral-curve proof generalizes the self-model argument in
`Langlands.Geometry.Manifold.OneParameterSubgroupExistence`.
-/
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime

/-! # One-parameter subgroups in a boundaryless model

The left translates of an integral curve through the identity are integral curves of the
same left-invariant vector field. They give a common time interval for local existence at
all points. Global existence and uniqueness then give a one-parameter subgroup with any
prescribed Lie algebra velocity.
-/

noncomputable section

open Set Filter Function Bundle
open scoped Manifold ContDiff Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

private theorem smooth_mulInvariantVectorField (v : GroupLieAlgebra I G) :
    ContMDiff I I.tangent ∞ (fun g : G ↦ (⟨g, mulInvariantVectorField v g⟩ : TangentBundle I G)) := by
  let zeroSection : G → TangentBundle I G := fun g ↦ TotalSpace.mk' E g 0
  let constant : G → TangentBundle I G := fun _ ↦ TotalSpace.mk' E 1 v
  have hzero : ContMDiff I I.tangent ∞ zeroSection := contMDiff_zeroSection _ _
  have hconst : ContMDiff I I.tangent ∞ constant := contMDiff_const
  have hpair := hzero.prodMk hconst
  have hprod : ContMDiff (I.tangent.prod I.tangent) (I.prod I).tangent ∞
      (equivTangentBundleProd I G I G).symm := contMDiff_equivTangentBundleProd_symm
  have hmul := (contMDiff_mul (G := G) I ∞).contMDiff_tangentMap (m := ∞) (by simp)
  have hmulD := (contMDiff_mul (G := G) I ∞).mdifferentiable (by simp)
  convert (hmul.comp hprod).comp hpair using 1
  funext g
  simp only [comp_apply, tangentMap, zeroSection, constant]
  ext
  · simp [equivTangentBundleProd]
  · rw [mfderiv_prod_eq_add_apply (hmulD _)]
    simp +instances [mulInvariantVectorField, equivTangentBundleProd]

private theorem mfderiv_leftTranslation_apply (v : GroupLieAlgebra I G) (g h : G) :
    mfderiv I I (fun x : G ↦ g * x) h (mulInvariantVectorField v h) =
      mulInvariantVectorField v (g * h) := by
  have hcomp : (fun x ↦ g * x) ∘ (fun x ↦ h * x) = (fun x ↦ g * h * x) := by
    funext x
    simp [mul_assoc]
  have hg : HasMFDerivAt I I (fun x : G ↦ g * x) (h * 1)
      (mfderiv I I (fun x : G ↦ g * x) h) := by
    rw [mul_one]
    exact mdifferentiableAt_mul_left.hasMFDerivAt
  have hc := (hg.comp (1 : G) (mdifferentiableAt_mul_left (a := h) (b := 1)).hasMFDerivAt).mfderiv
  rw [hcomp] at hc
  show _ = mfderiv I I (fun x : G ↦ g * h * x) 1 v
  rw [hc]
  rfl

private theorem integralCurveOn_leftTranslation {γ : ℝ → G} {v : GroupLieAlgebra I G} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ (mulInvariantVectorField v) s) (g : G) :
    IsMIntegralCurveOn (fun t ↦ g * γ t) (mulInvariantVectorField v) s := by
  intro t ht
  have h := (mdifferentiableAt_mul_left (I := I) (a := g)
    (b := γ t)).hasMFDerivAt.comp_hasMFDerivWithinAt t (hγ t ht)
  refine h.congr_mfderiv ?_
  ext
  simp [mfderiv_leftTranslation_apply]

private theorem hasDerivAt_at_identity {γ : ℝ → G} {v : GroupLieAlgebra I G}
    (hγ : IsMIntegralCurve γ (mulInvariantVectorField v)) (h0 : γ 0 = 1) :
    HasDerivAt (extChartAt I (1 : G) ∘ γ) v 0 := by
  have h := (hγ.isMIntegralCurveAt 0).eventually_hasDerivAt.self_of_nhds
  rw [h0, tangentCoordChange_self (mem_extChartAt_source (I := I) (1 : G))] at h
  have hfield : mulInvariantVectorField v (1 : G) = v := by
    have hleft : (fun x : G ↦ 1 * x) = id := funext one_mul
    show mfderiv I I (fun x : G ↦ 1 * x) 1 v = v
    rw [hleft, mfderiv_id]
    rfl
  simpa only [hfield, ContinuousLinearMap.id_apply] using h

/-- Every Lie algebra vector of a Hausdorff real Lie group in a boundaryless model
with complete model space is the initial velocity of a one-parameter subgroup. The subgroup
is the integral curve through the identity of the associated left-invariant vector field. -/
theorem exists_oneParameterSubgroup_isMIntegralCurve [I.Boundaryless] [CompleteSpace E] [T2Space G]
    (v : GroupLieAlgebra I G) :
    ∃ γ : ℝ → G, γ 0 = 1 ∧ (∀ s t, γ (s + t) = γ s * γ t) ∧
      IsMIntegralCurve γ (mulInvariantVectorField v) ∧
      HasDerivAt (extChartAt I (1 : G) ∘ γ) v 0 := by
  have hv : ContMDiff I I.tangent 1
      (fun g : G ↦ (⟨g, mulInvariantVectorField v g⟩ : TangentBundle I G)) :=
    (smooth_mulInvariantVectorField v).of_le (by simp)
  obtain ⟨γ₀, hγ₀0, hγ₀⟩ :=
    exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless 0 (hv.contMDiffAt (x := (1 : G)))
  obtain ⟨ε, hε, hlocal⟩ := isMIntegralCurveAt_iff'.mp hγ₀
  have hball : Metric.ball (0 : ℝ) ε = Ioo (-ε) ε := by
    rw [Real.ball_eq_Ioo]
    simp
  rw [hball] at hlocal
  obtain ⟨γ, h0, hγ⟩ := exists_isMIntegralCurve_of_isMIntegralCurveOn hv hε
    (fun x ↦ ⟨fun t ↦ x * γ₀ t, by simp [hγ₀0], integralCurveOn_leftTranslation hlocal x⟩) 1
  refine ⟨γ, h0, ?_, hγ, hasDerivAt_at_identity hγ h0⟩
  intro s t
  have hshift : IsMIntegralCurve (γ ∘ (· + s)) (mulInvariantVectorField v) := hγ.comp_add s
  have htranslate : IsMIntegralCurve (fun t ↦ γ s * γ t) (mulInvariantVectorField v) :=
    isMIntegralCurve_iff_isMIntegralCurveOn.2
      (integralCurveOn_leftTranslation (isMIntegralCurve_iff_isMIntegralCurveOn.1 hγ) (γ s))
  have heq := congrFun
    (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hv hshift htranslate
      (by simp [h0])) t
  simpa [add_comm] using heq

variable [I.Boundaryless] [CompleteSpace E] [T2Space G]

/-- The one-parameter subgroup obtained from the integral curve through `1`. -/
noncomputable def boundarylessOneParameterSubgroup (v : GroupLieAlgebra I G) :
    Multiplicative ℝ →* G :=
  let h := exists_oneParameterSubgroup_isMIntegralCurve v
  { toFun := fun t ↦ h.choose t.toAdd
    map_one' := h.choose_spec.1
    map_mul' := fun s t ↦ h.choose_spec.2.1 s.toAdd t.toAdd }

/-- The underlying real curve is integral for the left-invariant field. -/
theorem isMIntegralCurve_boundarylessOneParameterSubgroup (v : GroupLieAlgebra I G) :
    IsMIntegralCurve (fun t ↦ boundarylessOneParameterSubgroup v (Multiplicative.ofAdd t))
      (mulInvariantVectorField v) :=
  (exists_oneParameterSubgroup_isMIntegralCurve v).choose_spec.2.2.1

/-- The extended chart at the identity reads the initial velocity as `v`. -/
theorem hasDerivAt_boundarylessOneParameterSubgroup (v : GroupLieAlgebra I G) :
    HasDerivAt (fun t ↦ extChartAt I (1 : G)
      (boundarylessOneParameterSubgroup v (Multiplicative.ofAdd t))) v 0 :=
  (exists_oneParameterSubgroup_isMIntegralCurve v).choose_spec.2.2.2

end Langlands.Geometry.Manifold
