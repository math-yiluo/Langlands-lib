/-
The proof of `contMDiff_mulInvariantVectorField_infty` in this file is adapted from the proof of
`contMDiff_mulInvariantVectorField` in `Mathlib/Geometry/Manifold/GroupLieAlgebra.lean` of Mathlib
(https://github.com/leanprover-community/mathlib4), commit
56a005855ea17e0b0958f73ec801ae140b0a1679, whose header reads:

  Copyright (c) 2024 Sébastien Gouëzel. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Sébastien Gouëzel

Mathlib's license, the Apache License, Version 2.0, is retained at `licenses/Mathlib/LICENSE`.
Modified in Langlands-lib, 30 November 2026: the proof, which there gives the smoothness order
`minSmoothness 𝕜 2` for Lie groups of order `minSmoothness 𝕜 3` over a general field, is adapted
to give the order `∞` for real Lie groups of order `∞` modelled on a real normed space `E`
(model `𝓘(ℝ, E)`). The other declarations of this file are not taken from Mathlib.
-/
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.IntegralCurve.Transform

/-! # Smooth one-parameter subgroups of a real Lie group

For a real Lie group `G` modelled on a complete real normed space `E`, every vector `v` of the
model space, read as a tangent vector at the identity, is the velocity at `0` of a `C^∞` group
homomorphism `ℝ → G` (`exists_oneParameterSubgroup_hasDerivAt`). The homomorphism is the
integral curve through `1` of the left-invariant vector field of `v`, given by the integral-curve
theory of Mathlib; this file adds the `C^∞` regularity of that field and of its integral curves.
-/

noncomputable section

open Set Filter Function Bundle
open scoped Manifold ContDiff Topology

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Manifold

section Bootstrap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Regularity of solutions of an autonomous ODE, finite order.** If `x' = F ∘ x` near `t₀`
and `F` is `C^n` at `x t₀`, then `x` is `C^n` at `t₀`. -/
theorem contDiffAt_nat_of_eventually_hasDerivAt {F : E → E} {x : ℝ → E} {t₀ : ℝ} (n : ℕ)
    (hF : ContDiffAt ℝ n F (x t₀)) (hx : ∀ᶠ t in 𝓝 t₀, HasDerivAt x (F (x t)) t) :
    ContDiffAt ℝ n x t₀ := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    obtain ⟨u, hu, h⟩ := hx.exists_mem
    exact ⟨u, hu, fun t ht ↦ (h t ht).continuousAt.continuousWithinAt⟩
  | succ k ih =>
    have hle : ((k : ℕ) : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.le_succ k
    have hk : ContDiffAt ℝ k x t₀ := ih (hF.of_le hle)
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun t ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (F (x t)), ?_, ?_⟩
    · obtain ⟨u, hu, h⟩ := hx.exists_mem
      exact ⟨u, hu, fun t ht ↦ (h t ht).hasFDerivAt⟩
    · have hFx : ContDiffAt ℝ k (fun t ↦ F (x t)) t₀ := (hF.of_le hle).comp t₀ hk
      exact contDiffAt_const.smulRight hFx

/-- **Regularity of solutions of an autonomous ODE.** If `x' = F ∘ x` near `t₀` and `F` is
`C^∞` at `x t₀`, then `x` is `C^∞` at `t₀`. -/
theorem contDiffAt_infty_of_eventually_hasDerivAt {F : E → E} {x : ℝ → E} {t₀ : ℝ}
    (hF : ContDiffAt ℝ ∞ F (x t₀)) (hx : ∀ᶠ t in 𝓝 t₀, HasDerivAt x (F (x t)) t) :
    ContDiffAt ℝ ∞ x t₀ :=
  contDiffAt_infty.2 fun n ↦
    contDiffAt_nat_of_eventually_hasDerivAt n (hF.of_le (by exact_mod_cast le_top)) hx

end Bootstrap

/-- A real Lie group is a Hausdorff space: it is `T1` as a charted space over a normed space,
and a `T1` topological group is Hausdorff. -/
theorem t2Space_of_lieGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Type*) [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    T2Space G := by
  have : T1Space G := ChartedSpace.t1Space E G
  have := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞ (G := G)
  infer_instance

section LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "IG" => 𝓘(ℝ, E)

/-- The left-invariant vector field of a vector of the Lie algebra is `C^∞` as a section of the
tangent bundle. -/
theorem contMDiff_mulInvariantVectorField_infty (v : GroupLieAlgebra IG G) :
    ContMDiff IG (ModelWithCorners.tangent IG) ∞
      (fun g : G ↦ (⟨g, mulInvariantVectorField v g⟩ : TangentBundle IG G)) := by
  let fg : G → TangentBundle IG G := fun g ↦ TotalSpace.mk' E g 0
  have sfg : ContMDiff IG (ModelWithCorners.tangent IG) ∞ fg := contMDiff_zeroSection _ _
  let fv : G → TangentBundle IG G := fun _ ↦ TotalSpace.mk' E 1 v
  have sfv : ContMDiff IG (ModelWithCorners.tangent IG) ∞ fv := contMDiff_const
  let F₁ : G → (TangentBundle IG G × TangentBundle IG G) := fun g ↦ (fg g, fv g)
  have S₁ : ContMDiff IG (ModelWithCorners.prod (ModelWithCorners.tangent IG) (ModelWithCorners.tangent IG)) ∞ F₁ := sfg.prodMk sfv
  let F₂ : (TangentBundle IG G × TangentBundle IG G) → TangentBundle (ModelWithCorners.prod IG IG) (G × G) :=
    (equivTangentBundleProd IG G IG G).symm
  have S₂ : ContMDiff (ModelWithCorners.prod (ModelWithCorners.tangent IG) (ModelWithCorners.tangent IG)) (ModelWithCorners.tangent (ModelWithCorners.prod IG IG)) ∞ F₂ :=
    contMDiff_equivTangentBundleProd_symm
  let F₃ : TangentBundle (ModelWithCorners.prod IG IG) (G × G) → TangentBundle IG G :=
    tangentMap (ModelWithCorners.prod IG IG) IG (fun p : G × G ↦ p.1 * p.2)
  have S₃ : ContMDiff (ModelWithCorners.tangent (ModelWithCorners.prod IG IG)) (ModelWithCorners.tangent IG) ∞ F₃ :=
    (contMDiff_mul IG ∞).contMDiff_tangentMap (m := ∞) (by simp)
  have hmulD : MDifferentiable (ModelWithCorners.prod IG IG) IG (fun p : G × G ↦ p.1 * p.2) :=
    (contMDiff_mul IG ∞).mdifferentiable (by simp)
  let S := (S₃.comp S₂).comp S₁
  convert S using 1
  funext g
  simp only [comp_apply, tangentMap, F₃, F₂, F₁, fg, fv]
  ext
  · simp [equivTangentBundleProd]
  · rw [mfderiv_prod_eq_add_apply (hmulD _)]
    simp +instances [mulInvariantVectorField, equivTangentBundleProd]

/-- Left translation carries the left-invariant vector field to itself. -/
theorem mfderiv_mul_left_mulInvariantVectorField (v : GroupLieAlgebra IG G) (g h : G) :
    mfderiv IG IG (fun x : G ↦ g * x) h (mulInvariantVectorField v h) =
      mulInvariantVectorField v (g * h) := by
  have hcomp : (fun x : G ↦ g * x) ∘ (fun x : G ↦ h * x) = (fun x : G ↦ g * h * x) := by
    funext x
    simp [mul_assoc]
  have hg : HasMFDerivAt IG IG (fun x : G ↦ g * x) (h * 1)
      (mfderiv IG IG (fun x : G ↦ g * x) h) := by
    rw [mul_one]
    exact mdifferentiableAt_mul_left.hasMFDerivAt
  have hc := (hg.comp (1 : G) (mdifferentiableAt_mul_left (a := h) (b := 1)).hasMFDerivAt).mfderiv
  rw [hcomp] at hc
  show _ = mfderiv IG IG (fun x : G ↦ g * h * x) 1 v
  rw [hc]
  rfl

omit [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- The value at the identity of the left-invariant vector field of `v` is `v`. -/
theorem mulInvariantVectorField_one (v : GroupLieAlgebra IG G) :
    mulInvariantVectorField v (1 : G) = v := by
  have h : (fun x : G ↦ 1 * x) = id := funext one_mul
  show mfderiv IG IG (fun x : G ↦ 1 * x) 1 v = v
  rw [h, mfderiv_id]
  rfl

/-- A left translate of an integral curve of a left-invariant vector field is again an integral
curve of the same field. -/
theorem isMIntegralCurveOn_mul_left {γ : ℝ → G} {v : GroupLieAlgebra IG G} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ (mulInvariantVectorField v) s) (g : G) :
    IsMIntegralCurveOn (fun t ↦ g * γ t) (mulInvariantVectorField v) s := by
  intro t ht
  have h := (mdifferentiableAt_mul_left (I := IG) (a := g)
    (b := γ t)).hasMFDerivAt.comp_hasMFDerivWithinAt t (hγ t ht)
  refine h.congr_mfderiv ?_
  ext
  simp [mfderiv_mul_left_mulInvariantVectorField]

/-- A left translate of a global integral curve of a left-invariant vector field is again a
global integral curve of the same field. -/
theorem isMIntegralCurve_mul_left {γ : ℝ → G} {v : GroupLieAlgebra IG G}
    (hγ : IsMIntegralCurve γ (mulInvariantVectorField v)) (g : G) :
    IsMIntegralCurve (fun t ↦ g * γ t) (mulInvariantVectorField v) :=
  isMIntegralCurve_iff_isMIntegralCurveOn.2
    (isMIntegralCurveOn_mul_left (isMIntegralCurve_iff_isMIntegralCurveOn.1 hγ) g)

/-- The left-invariant vector field of `v` has a global integral curve through the identity. -/
theorem exists_isMIntegralCurve_mulInvariantVectorField [CompleteSpace E]
    (v : GroupLieAlgebra IG G) :
    ∃ γ : ℝ → G, γ 0 = 1 ∧ IsMIntegralCurve γ (mulInvariantVectorField v) := by
  have : T2Space G := t2Space_of_lieGroup E G
  have hv1 : ContMDiff IG (ModelWithCorners.tangent IG) 1
      (fun g : G ↦ (⟨g, mulInvariantVectorField v g⟩ : TangentBundle IG G)) :=
    (contMDiff_mulInvariantVectorField_infty v).of_le (by simp)
  obtain ⟨γ₀, h0, hγ₀⟩ :=
    exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless 0 (hv1.contMDiffAt (x := (1 : G)))
  obtain ⟨ε, hε, hγε⟩ := isMIntegralCurveAt_iff'.mp hγ₀
  have hball : Metric.ball (0 : ℝ) ε = Ioo (-ε) ε := by
    rw [Real.ball_eq_Ioo]
    simp
  rw [hball] at hγε
  exact exists_isMIntegralCurve_of_isMIntegralCurveOn hv1 hε
    (fun x ↦ ⟨fun t ↦ x * γ₀ t, by simp [h0], isMIntegralCurveOn_mul_left hγε x⟩) 1

/-- An integral curve through the identity of a left-invariant vector field is a group
homomorphism from `ℝ`. -/
theorem map_add_of_isMIntegralCurve_mulInvariant {γ : ℝ → G} {v : GroupLieAlgebra IG G}
    (hγ : IsMIntegralCurve γ (mulInvariantVectorField v)) (h0 : γ 0 = 1) (s t : ℝ) :
    γ (s + t) = γ s * γ t := by
  have : T2Space G := t2Space_of_lieGroup E G
  have hv1 : ContMDiff IG (ModelWithCorners.tangent IG) 1
      (fun g : G ↦ (⟨g, mulInvariantVectorField v g⟩ : TangentBundle IG G)) :=
    (contMDiff_mulInvariantVectorField_infty v).of_le (by simp)
  have h1 : IsMIntegralCurve (γ ∘ (· + s)) (mulInvariantVectorField v) := hγ.comp_add s
  have h2 : IsMIntegralCurve (fun t ↦ γ s * γ t) (mulInvariantVectorField v) :=
    isMIntegralCurve_mul_left hγ (γ s)
  have h := congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hv1 h1 h2
    (by simp [h0])) t
  simpa [add_comm] using h

/-- In the chart at the identity, an integral curve through the identity of the left-invariant
vector field of `v` has velocity `v` at time `0`. -/
theorem hasDerivAt_extChartAt_comp_of_isMIntegralCurve_mulInvariant {γ : ℝ → G}
    {v : GroupLieAlgebra IG G} (hγ : IsMIntegralCurve γ (mulInvariantVectorField v))
    (h0 : γ 0 = 1) :
    HasDerivAt (extChartAt IG (1 : G) ∘ γ) v 0 := by
  have h := (hγ.isMIntegralCurveAt 0).eventually_hasDerivAt.self_of_nhds
  rw [h0] at h
  have e1 : tangentCoordChange IG (1 : G) 1 1 (mulInvariantVectorField v (1 : G)) = v := by
    rw [tangentCoordChange_self (mem_extChartAt_source (I := IG) (1 : G))]
    exact mulInvariantVectorField_one v
  rw [e1] at h
  exact h

/-- An integral curve through the identity of a left-invariant vector field is `C^∞`. -/
theorem contMDiff_of_isMIntegralCurve_mulInvariant {γ : ℝ → G} {v : GroupLieAlgebra IG G}
    (hγ : IsMIntegralCurve γ (mulInvariantVectorField v)) (h0 : γ 0 = 1) :
    ContMDiff 𝓘(ℝ, ℝ) IG ∞ γ := by
  have hv := contMDiff_mulInvariantVectorField_infty (G := G) v
  let φ := extChartAt IG (1 : G)
  let F : E → E := fun y ↦ tangentCoordChange IG (φ.symm y) 1 (φ.symm y)
    (mulInvariantVectorField v (φ.symm y))
  have hF : ContDiffAt ℝ ∞ F (φ 1) := by
    have h := hv.contMDiffAt (x := (1 : G))
    rw [contMDiffAt_iff] at h
    have h2 := h.2
    rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h2
    exact h2.snd
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (φ ∘ γ) (F ((φ ∘ γ) t)) t := by
    have h1 := (hγ.isMIntegralCurveAt 0).eventually_hasDerivAt
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ φ.source :=
      hγ.continuous.continuousAt.preimage_mem_nhds (by rw [h0]; exact extChartAt_source_mem_nhds 1)
    filter_upwards [h1, h2] with t ht hs
    rw [h0] at ht
    have hinv : φ.symm (φ (γ t)) = γ t := φ.left_inv hs
    simp only [comp_apply, F]
    rw [hinv]
    exact ht
  have hx0 : ContDiffAt ℝ ∞ (φ ∘ γ) 0 :=
    contDiffAt_infty_of_eventually_hasDerivAt (by rw [comp_apply, h0]; exact hF) hev
  have hγ0 : ContMDiffAt 𝓘(ℝ, ℝ) IG ∞ γ 0 := by
    rw [contMDiffAt_iff_target]
    refine ⟨hγ.continuous.continuousAt, ?_⟩
    rw [h0]
    exact hx0.contMDiffAt
  intro t₀
  have hshift : ContMDiffAt 𝓘(ℝ, ℝ) IG ∞ (fun t ↦ γ (t - t₀)) t₀ := by
    have h : ContMDiffAt 𝓘(ℝ, ℝ) IG ∞ γ (t₀ - t₀) := by simpa using hγ0
    have hsub : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ ↦ t - t₀) t₀ :=
      ((contDiff_id.sub contDiff_const : ContDiff ℝ ∞ (fun t : ℝ ↦ t - t₀))).contMDiff.contMDiffAt
    exact h.comp (f := fun t : ℝ ↦ t - t₀) t₀ hsub
  have hprod : ContMDiffAt 𝓘(ℝ, ℝ) IG ∞ (fun t ↦ γ t₀ * γ (t - t₀)) t₀ :=
    contMDiffAt_const.mul hshift
  refine hprod.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  show γ t = γ t₀ * γ (t - t₀)
  rw [← map_add_of_isMIntegralCurve_mulInvariant hγ h0]
  congr 1
  ring

/-- **Smooth one-parameter subgroups with prescribed velocity.** For every vector `v` of the
model space, read as a tangent vector at the identity, there is a `C^∞` group homomorphism
`γ : ℝ → G` whose velocity at `0`, in the chart at the identity, is `v`. -/
theorem exists_oneParameterSubgroup_hasDerivAt [CompleteSpace E] (v : E) :
    ∃ γ : ℝ → G, ContMDiff 𝓘(ℝ, ℝ) IG ∞ γ ∧ (∀ s t, γ (s + t) = γ s * γ t) ∧
      HasDerivAt (extChartAt IG (1 : G) ∘ γ) v 0 := by
  obtain ⟨γ, h0, hγ⟩ :=
    exists_isMIntegralCurve_mulInvariantVectorField (G := G) (v : GroupLieAlgebra IG G)
  exact ⟨γ, contMDiff_of_isMIntegralCurve_mulInvariant hγ h0,
    map_add_of_isMIntegralCurve_mulInvariant hγ h0,
    hasDerivAt_extChartAt_comp_of_isMIntegralCurve_mulInvariant hγ h0⟩

end LieGroup

end Langlands.Geometry.Manifold
