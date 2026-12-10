import Langlands.Geometry.Manifold.SmoothGroupParametricIntegral

/-! # Smooth parameter integrals in local coordinates -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Manifold

open Filter Set MeasureTheory
open scoped ContDiff _root_.Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {A J : Type*} [Fintype J] {S : Set E}

/-- Local differentiation under the integral when derivatives of an indexed
family expand through the other members with smooth coefficients. -/
theorem contDiffOn_integral_of_coordinateDerivatives (hS : IsOpen S)
    (f : A → X → E → ℂ) (step : J → A → A) (L : J → E → E →L[ℝ] ℝ)
    (hL : ∀ j, ContDiffOn ℝ ∞ (L j) S)
    (hder : ∀ a x y, y ∈ S → HasFDerivAt (f a x)
      (∑ j, (L j y).smulRight (f (step j a) x y)) y)
    (hmeas : ∀ a y, y ∈ S → AEStronglyMeasurable (fun x => f a x y) μ)
    (hdom : ∀ a y, y ∈ S → ∃ U ∈ 𝓝 y, ∃ b : X → ℝ, Integrable b μ ∧
      ∀ x z, z ∈ U → ‖f a x z‖ ≤ b x) :
    ∀ a, ContDiffOn ℝ ∞ (fun y => ∫ x, f a x y ∂μ) S := by
  let g (a : A) (y : E) := ∫ x, f a x y ∂μ
  have hint (a : A) (y : E) (hy : y ∈ S) : Integrable (fun x => f a x y) μ := by
    obtain ⟨U, hU, b, hb, hle⟩ := hdom a y hy
    exact hb.mono' (hmeas a y hy) (Eventually.of_forall fun x => hle x y (mem_of_mem_nhds hU))
  have hD (a : A) (y : E) (hy : y ∈ S) :
      HasFDerivAt (g a) (∑ j, (L j y).smulRight (g (step j a) y)) y := by
    choose U hU b hb hle using fun j : J => hdom (step j a) y hy
    let F' (z : E) (x : X) := ∑ j, (L j z).smulRight (f (step j a) x z)
    let V : Set E := (S ∩ ⋂ j, U j) ∩ ⋂ j, {z | ‖L j z‖ < ‖L j y‖ + 1}
    have hV : V ∈ 𝓝 y := by
      refine inter_mem (inter_mem (hS.mem_nhds hy) (iInter_mem.mpr hU)) ?_
      refine iInter_mem.mpr fun j => ?_
      exact ((hL j).continuousOn.continuousAt (hS.mem_nhds hy)).norm.eventually
        (gt_mem_nhds (lt_add_one _))
    let bound (x : X) := ∑ j, (‖L j y‖ + 1) * b j x
    have hbint : Integrable bound μ :=
      integrable_finsetSum (f := fun j x => (‖L j y‖ + 1) * b j x)
        Finset.univ fun j _ => (hb j).const_mul _
    have hterm (j : J) : Integrable (fun x => (L j y).smulRight (f (step j a) x y)) μ :=
      (ContinuousLinearMap.smulRightL ℝ E ℂ (L j y)).integrable_comp (hint _ _ hy)
    have hF'meas : AEStronglyMeasurable (F' y) μ := by
      have hsum : Integrable (fun x => ∑ j : J,
          (L j y).smulRight (f (step j a) x y)) μ :=
        integrable_finsetSum (f := fun j x => (L j y).smulRight (f (step j a) x y))
          Finset.univ fun j _ => hterm j
      exact hsum.aestronglyMeasurable
    have hbound : ∀ᵐ x ∂μ, ∀ z ∈ V, ‖F' z x‖ ≤ bound x := by
      refine Eventually.of_forall fun x z hz => ?_
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul (mem_iInter.mp hz.2 j).le (hle j x z (mem_iInter.mp hz.1.2 j))
        (norm_nonneg _) (by positivity)
    have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun z x => f a x z) (F' := F') (bound := bound) hV
      (mem_of_superset (hS.mem_nhds hy) fun z hz => hmeas a z hz)
      (hint a y hy) hF'meas hbound hbint
      (Eventually.of_forall fun x z hz => hder a x z hz.1.1)
    have hv : ∫ x, F' y x ∂μ = ∑ j, (L j y).smulRight (g (step j a) y) := by
      change ∫ x, ∑ j, (L j y).smulRight (f (step j a) x y) ∂μ = _
      rw [integral_finsetSum (f := fun j x => (L j y).smulRight (f (step j a) x y))
        Finset.univ fun j _ => hterm j]
      exact Finset.sum_congr rfl fun j _ =>
        (ContinuousLinearMap.smulRightL ℝ E ℂ (L j y)).integral_comp_comm (hint (step j a) y hy)
    rw [← hv]
    exact hd
  intro a
  refine contDiffOn_infty.mpr (fun n => ?_)
  induction n generalizing a with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun y hy => (hD a y hy).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hS.uniqueDiffOn]
    refine ⟨fun h => ((show (n : ℕ∞ω) ≠ ω by simp) h).elim, _, ?_,
      fun y hy => (hD a y hy).hasFDerivWithinAt⟩
    exact ContDiffOn.sum fun j _ => ((hL j).of_le (by simp)).smulRight (ih (step j a))

section LieGroup

variable [FiniteDimensional ℝ E] {G : Type*} [Group G] [TopologicalSpace G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] {U : Set G}

/-- Local differentiation under the integral on a Lie group using a family
closed under invariant differentiation on an open set. -/
theorem contMDiffOn_integral_of_dominated_invariantDerivatives (hU : IsOpen U)
    (f : A → X → G → ℂ) (step : GroupLieAlgebra 𝓘(ℝ, E) G → A → A)
    (hs : ∀ a x, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (f a x) U)
    (hder : ∀ a x D y, y ∈ U →
      groupDirectionalValue 𝓘(ℝ, E) D (f a x) y = f (step D a) x y)
    (hmeas : ∀ a y, y ∈ U → AEStronglyMeasurable (fun x => f a x y) μ)
    (hdom : ∀ a y, y ∈ U → ∃ V ∈ 𝓝 y, ∃ b : X → ℝ, Integrable b μ ∧
      ∀ x z, z ∈ V → ‖f a x z‖ ≤ b x) :
    ∀ a, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun y => ∫ x, f a x y ∂μ) U := by
  intro a y hy
  let e := extChartAt 𝓘(ℝ, E) y
  let S := e.target ∩ e.symm ⁻¹' U
  have hψ := contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) y
  have hS : IsOpen S := hψ.continuousOn.isOpen_inter_preimage
    (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) y) hU
  have hey : e y ∈ S := by
    refine ⟨e.map_source (mem_extChartAt_source y), ?_⟩
    change e.symm (e y) ∈ U
    rwa [e.left_inv (mem_extChartAt_source y)]
  have hψS := hψ.mono (inter_subset_left : S ⊆ e.target)
  obtain ⟨D, L, hL, hExp⟩ := exists_invariantDerivativeExpansion_at e.symm hS hψS
  have hder' (b : A) (x : X) (z : E) (hz : z ∈ S) :
      HasFDerivAt (fun t => f b x (e.symm t))
        (∑ j, (L j z).smulRight (f (step (D j) b) x (e.symm z))) z := by
    have h := hExp (f b x) z hz ((hs b x _ hz.2).contMDiffAt (hU.mem_nhds hz.2))
    simpa only [Function.comp_def, hder b x _ _ hz.2] using h
  have hdom' (b : A) (z : E) (hz : z ∈ S) :
      ∃ V ∈ 𝓝 z, ∃ c : X → ℝ, Integrable c μ ∧
        ∀ x t, t ∈ V → ‖f b x (e.symm t)‖ ≤ c x := by
    obtain ⟨V, hV, c, hc, hbound⟩ := hdom b (e.symm z) hz.2
    have ht := ((hψS z hz).continuousWithinAt.continuousAt (hS.mem_nhds hz)).tendsto
    exact ⟨e.symm ⁻¹' V, ht hV, c, hc, fun x t ht' => hbound x (e.symm t) ht'⟩
  have hcoord := contDiffOn_integral_of_coordinateDerivatives hS
    (fun b x z => f b x (e.symm z)) (fun j => step (D j)) L hL hder'
    (fun b z hz => hmeas b (e.symm z) hz.2) hdom' a
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ,
    contMDiffAt_iff_contDiffAt]
  exact (hcoord (e y) hey).contDiffAt (hS.mem_nhds hey)

end LieGroup

end Langlands.Geometry.Manifold
