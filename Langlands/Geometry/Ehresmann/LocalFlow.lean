/-
Two proofs in this file adapt Mathlib (https://github.com/leanprover-community/mathlib4)
at commit 56a005855ea17e0b0958f73ec801ae140b0a1679.

The upstream notice in `Mathlib/Analysis/ODE/ExistUnique.lean` reads as follows.

  Copyright (c) 2026 Winston Yin. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Winston Yin

The upstream notice in `Mathlib/Analysis/ODE/PicardLindelof.lean` reads as follows.

  Copyright (c) 2021 Yury Kudryashov. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Yury Kudryashov, Winston Yin

The Apache License, Version 2.0, is retained at `licenses/Mathlib/LICENSE`.
Modified in Langlands-lib, 5 December 2026. `exists_flow_mem_closedBall` adapts the solution
and continuity proofs in `ExistUnique.lean` to record an explicit bound on the solution values.
`exists_local_flow` adapts the estimates in `PicardLindelof.lean` to a product field with a
frozen parameter and constrains the solution to a prescribed neighbourhood.
-/
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Local flows of parametrized vector fields on normed spaces -/

noncomputable section

open Set Metric Topology Filter Function
open scoped NNReal

namespace Langlands.Geometry.Ehresmann

section PicardLindelof

open ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The Picard–Lindelöf local flow, with its curves kept in the ball where the hypotheses
hold and with joint continuity in the initial point and the time. -/
theorem exists_flow_mem_closedBall {f : ℝ → E → E} {tmin tmax : ℝ} {t₀ : Icc tmin tmax}
    {x₀ : E} {a r L K : ℝ≥0} (hf : IsPicardLindelof f t₀ x₀ a r L K) :
    ∃ α : E → ℝ → E, (∀ x ∈ closedBall x₀ r, α x t₀ = x ∧
      ∀ t ∈ Icc tmin tmax, α x t ∈ closedBall x₀ a ∧
        HasDerivWithinAt (α x) (f t (α x t)) (Icc tmin tmax) t) ∧
      ContinuousOn (uncurry α) (closedBall x₀ r ×ˢ Icc tmin tmax) := by
  classical
  have (x) (hx : x ∈ closedBall x₀ r) := FunSpace.exists_isFixedPt_next hf hx
  choose α hα using this
  set α' := fun (x : E) ↦ if hx : x ∈ closedBall x₀ r then
    α x hx |>.compProj else 0 with hα'
  have key : ∀ x ∈ closedBall x₀ r, α' x t₀ = x ∧
      ∀ t ∈ Icc tmin tmax, α' x t ∈ closedBall x₀ a ∧
        HasDerivWithinAt (α' x) (f t (α' x t)) (Icc tmin tmax) t := by
    intro x hx
    refine ⟨?_, fun t ht ↦ ⟨?_, ?_⟩⟩
    · rw [hα']
      beta_reduce
      rw [dite_eq_left hx, FunSpace.compProj_val, ← hα, FunSpace.next_apply₀]
    · rw [hα']
      beta_reduce
      rw [dite_eq_left hx]
      exact (α x hx).compProj_mem_closedBall hf.mul_max_le
    · rw [hα']
      beta_reduce
      rw [dite_eq_left hx, FunSpace.compProj_apply]
      apply hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
        (α x hx |>.continuous_compProj.continuousOn)
        (fun _ ht' ↦ α x hx |>.compProj_mem_closedBall hf.mul_max_le)
        x ht |>.congr_of_mem _ ht
      intro t' ht'
      nth_rw 1 [← hα]
      rw [FunSpace.compProj_of_mem ht', FunSpace.next_apply]
  obtain ⟨L', h⟩ := FunSpace.exists_forall_closedBall_funSpace_dist_le_mul hf
  have hlip : ∀ t ∈ Icc tmin tmax, LipschitzOnWith L' (α' · t) (closedBall x₀ r) := by
    refine fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    simp_rw [hα']
    rw [dite_eq_left hx, dite_eq_left hy, FunSpace.compProj_apply, FunSpace.compProj_apply,
      ← FunSpace.toContinuousMap_apply_eq_apply, ← FunSpace.toContinuousMap_apply_eq_apply]
    have : Nonempty (Icc tmin tmax) := ⟨t₀⟩
    apply ContinuousMap.dist_le_iff_of_nonempty.mp
    exact h x y hx hy (α x hx) (α y hy) (hα x hx) (hα y hy)
  refine ⟨α', key, ?_⟩
  apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ L' _ hlip
  exact fun x hx ↦ HasDerivWithinAt.continuousOn fun t ht ↦ ((key x hx).2 t ht).2

end PicardLindelof

variable {H P : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

/-- A `C¹` parametrized vector field `f : H × P → H` has, near `q₀ = (z₀, v₀)`, a local flow
`α q t` (initial point `q.1`, parameter `q.2`) defined for times in `[-ε, ε]`, whose curves stay in
a prescribed neighbourhood `U` of `z₀` and which is jointly continuous in the initial point, the
parameter and the time. -/
theorem exists_local_flow {f : H × P → H} {q₀ : H × P} {U : Set H} (hU : U ∈ 𝓝 q₀.1)
    (hf : ContDiffAt ℝ 1 f q₀) :
    ∃ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∃ α : H × P → ℝ → H,
      (∀ q ∈ closedBall q₀ r, α q 0 = q.1 ∧
        ∀ t ∈ Icc (-ε) ε, α q t ∈ U ∧
          HasDerivWithinAt (α q) (f (α q t, q.2)) (Icc (-ε) ε) t) ∧
      ContinuousOn (uncurry α) (closedBall q₀ r ×ˢ Icc (-ε) ε) := by
  set G : H × P → H × P := fun q ↦ (f q, 0) with hG
  have hGd : ContDiffAt ℝ 1 G q₀ := hf.prodMk contDiffAt_const
  obtain ⟨K, s, hs, hl⟩ := hGd.exists_lipschitzOnWith
  have hs' : s ∩ Prod.fst ⁻¹' U ∈ 𝓝 q₀ :=
    inter_mem hs (continuous_fst.continuousAt.preimage_mem_nhds hU)
  obtain ⟨a, ha : 0 < a, has⟩ := Metric.mem_nhds_iff.mp hs'
  set L := K * a + ‖G q₀‖ + 1 with hL
  have hL0 : 0 < L := by positivity
  have hb (x : H × P) (hx : x ∈ closedBall q₀ (a / 2)) : ‖G x‖ ≤ L := by
    rw [hL]
    calc
      ‖G x‖ ≤ ‖G x - G q₀‖ + ‖G q₀‖ := norm_le_norm_sub_add _ _
      _ ≤ K * ‖x - q₀‖ + ‖G q₀‖ := by
        gcongr
        apply hl.norm_sub_le _ (mem_of_mem_nhds hs)
        exact (subset_trans (closedBall_subset_ball (half_lt_self ha)) has hx).1
      _ ≤ K * a + ‖G q₀‖ := by
        gcongr
        rw [← mem_closedBall_iff_norm]
        exact closedBall_subset_closedBall (half_le_self (le_of_lt ha)) hx
      _ ≤ L := le_add_of_nonneg_right zero_le_one
  set ε := a / L / 2 / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hPL : IsPicardLindelof (fun _ ↦ G) (tmin := -ε) (tmax := ε)
      ⟨0, by simp [le_of_lt hε0]⟩ q₀ (.mk (a / 2) (half_pos ha).le)
      ((.mk (a / 2) (half_pos ha).le) / 2) (.mk L hL0.le) K := by
    apply IsPicardLindelof.of_time_independent hb <|
      hl.mono <| fun x hx ↦
        (subset_trans (closedBall_subset_ball (half_lt_self ha)) has hx).1
    simp [ε, field]
    norm_num
  obtain ⟨β, hβ, hβc⟩ := exists_flow_mem_closedBall hPL
  have hsnd : ∀ q ∈ closedBall q₀ (a / 2 / 2), ∀ t ∈ Icc (-ε) ε, (β q t).2 = q.2 := by
    intro q hq t ht
    have hq' : q ∈ closedBall q₀ (((.mk (a / 2) (half_pos ha).le : ℝ≥0) / 2 : ℝ≥0) : ℝ) := by
      simpa using hq
    have hconst := constant_of_has_deriv_right_zero (f := fun t ↦ (β q t).2) (a := -ε) (b := ε)
      (continuous_snd.comp_continuousOn
        (HasDerivWithinAt.continuousOn fun t ht ↦ ((hβ q hq').2 t ht).2))
      (fun t ht ↦ by
        have h1 := ((hβ q hq').2 t (Ico_subset_Icc_self ht)).2
        have h2 : HasDerivWithinAt (fun t ↦ (β q t).2) (0 : P) (Icc (-ε) ε) t := by
          have := (hasFDerivAt_snd (𝕜 := ℝ) (E := H) (F := P) (p := β q t)).comp_hasDerivWithinAt
            t h1
          simp only [hG, ContinuousLinearMap.coe_snd'] at this
          exact this
        exact (h2.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)))
    have h0 : (0 : ℝ) ∈ Icc (-ε) ε := by simp [le_of_lt hε0]
    rw [hconst t ht, ← hconst 0 h0]
    have := (hβ q hq').1
    simp only at this
    rw [this]
  refine ⟨ε, hε0, a / 2 / 2, by positivity, fun q t ↦ (β q t).1, fun q hq ↦ ?_, ?_⟩
  · have hq' : q ∈ closedBall q₀ (((.mk (a / 2) (half_pos ha).le : ℝ≥0) / 2 : ℝ≥0) : ℝ) := by
      simpa using hq
    refine ⟨by simpa using congrArg Prod.fst (hβ q hq').1, fun t ht ↦ ⟨?_, ?_⟩⟩
    · have hm := ((hβ q hq').2 t ht).1
      have hm' : β q t ∈ closedBall q₀ (a / 2) := by simpa using hm
      exact (has (closedBall_subset_ball (half_lt_self ha) hm')).2
    · have hd := ((hβ q hq').2 t ht).2.fst
      have he : β q t = ((β q t).1, q.2) := Prod.ext rfl (hsnd q hq t ht)
      simp only [hG] at hd
      rw [he] at hd
      exact hd
  · have : closedBall q₀ (a / 2 / 2) ×ˢ Icc (-ε) ε =
        closedBall q₀ (((.mk (a / 2) (half_pos ha).le : ℝ≥0) / 2 : ℝ≥0) : ℝ) ×ˢ Icc (-ε) ε := by
      congr 2
    rw [this]
    exact continuous_fst.comp_continuousOn hβc

omit [CompleteSpace H] [CompleteSpace P] in
/-- A `C¹` parametrized vector field is Lipschitz in the space variable, for a fixed parameter,
near any point. -/
theorem exists_lipschitzOnWith_slice {f : H × P → H} {q₀ : H × P}
    (hf : ContDiffAt ℝ 1 f q₀) :
    ∃ K : ℝ≥0, ∃ s ∈ 𝓝 q₀.1, LipschitzOnWith K (fun z ↦ f (z, q₀.2)) s := by
  have h : ContDiffAt ℝ 1 (fun z ↦ f (z, q₀.2)) q₀.1 := by
    have : ContDiffAt ℝ 1 (fun z : H ↦ (z, q₀.2)) q₀.1 := contDiffAt_id.prodMk contDiffAt_const
    exact ContDiffAt.comp (g := f) q₀.1 (by simpa using hf) this
  exact h.exists_lipschitzOnWith

omit [CompleteSpace H] [CompleteSpace P] in
/-- Local uniqueness for solutions of an autonomous ODE with locally Lipschitz right-hand side,
on a closed interval and near an interior or boundary time. -/
theorem eventuallyEq_of_lipschitzOnWith {f g : ℝ → H} {F : H → H} {K : ℝ≥0} {s : Set H}
    {a b t : ℝ} (ht : t ∈ Icc a b) (hF : LipschitzOnWith K F s)
    (hf : ∀ᶠ t' in 𝓝[Icc a b] t, HasDerivWithinAt f (F (f t')) (Icc a b) t' ∧ f t' ∈ s)
    (hg : ∀ᶠ t' in 𝓝[Icc a b] t, HasDerivWithinAt g (F (g t')) (Icc a b) t' ∧ g t' ∈ s)
    (heq : f t = g t) :
    ∀ᶠ t' in 𝓝[Icc a b] t, f t' = g t' := by
  have hfg := hf.and hg
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hfg
  obtain ⟨δ, hδ, hδP⟩ := hfg
  set c := min b (t + δ / 2)
  set d := max a (t - δ / 2)
  have hsub : ∀ t' ∈ Icc d c, t' ∈ Icc a b ∧ dist t' t < δ := by
    intro t' ht'
    have h1 : a ≤ t' := le_trans (le_max_left _ _) ht'.1
    have h2 : t' ≤ b := le_trans ht'.2 (min_le_left _ _)
    have h3 : t - δ / 2 ≤ t' := le_trans (le_max_right _ _) ht'.1
    have h4 : t' ≤ t + δ / 2 := le_trans ht'.2 (min_le_right _ _)
    refine ⟨⟨h1, h2⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hP : ∀ t' ∈ Icc d c, (HasDerivWithinAt f (F (f t')) (Icc a b) t' ∧ f t' ∈ s) ∧
      (HasDerivWithinAt g (F (g t')) (Icc a b) t' ∧ g t' ∈ s) := fun t' ht' ↦
    hδP (hsub t' ht').2 (hsub t' ht').1
  have hdc : Icc d c ⊆ Icc a b := fun t' ht' ↦ (hsub t' ht').1
  have hcontf : ContinuousOn f (Icc d c) := fun t' ht' ↦
    ((hP t' ht').1.1.continuousWithinAt).mono hdc
  have hcontg : ContinuousOn g (Icc d c) := fun t' ht' ↦
    ((hP t' ht').2.1.continuousWithinAt).mono hdc
  have htc : t ≤ c := le_min ht.2 (by linarith)
  have hdt : d ≤ t := max_le ht.1 (by linarith)
  have hright : EqOn f g (Icc t c) := by
    have hsub' : Icc t c ⊆ Icc d c := Icc_subset_Icc_left hdt
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ F) (s := fun _ ↦ s)
      (fun _ _ ↦ hF) (hcontf.mono hsub') ?_ (fun t' ht' ↦ (hP t' (hsub' (Ico_subset_Icc_self ht'))).1.2)
      (hcontg.mono hsub') ?_ (fun t' ht' ↦ (hP t' (hsub' (Ico_subset_Icc_self ht'))).2.2) heq
    · intro t' ht'
      have hmem : t' ∈ Ico a b := ⟨(hsub t' (hsub' (Ico_subset_Icc_self ht'))).1.1,
        lt_of_lt_of_le ht'.2 (min_le_left _ _)⟩
      exact (hP t' (hsub' (Ico_subset_Icc_self ht'))).1.1.mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hmem)
    · intro t' ht'
      have hmem : t' ∈ Ico a b := ⟨(hsub t' (hsub' (Ico_subset_Icc_self ht'))).1.1,
        lt_of_lt_of_le ht'.2 (min_le_left _ _)⟩
      exact (hP t' (hsub' (Ico_subset_Icc_self ht'))).2.1.mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hmem)
  have hleft : EqOn f g (Icc d t) := by
    have hsub' : Icc d t ⊆ Icc d c := Icc_subset_Icc_right htc
    refine ODE_solution_unique_of_mem_Icc_left (v := fun _ ↦ F) (s := fun _ ↦ s)
      (fun _ _ ↦ hF) (hcontf.mono hsub') ?_ (fun t' ht' ↦ (hP t' (hsub' (Ioc_subset_Icc_self ht'))).1.2)
      (hcontg.mono hsub') ?_ (fun t' ht' ↦ (hP t' (hsub' (Ioc_subset_Icc_self ht'))).2.2) heq
    · intro t' ht'
      have hmem : t' ∈ Ioc a b := ⟨lt_of_le_of_lt (le_max_left _ _) ht'.1,
        (hsub t' (hsub' (Ioc_subset_Icc_self ht'))).1.2⟩
      exact (hP t' (hsub' (Ioc_subset_Icc_self ht'))).1.1.mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem hmem)
    · intro t' ht'
      have hmem : t' ∈ Ioc a b := ⟨lt_of_le_of_lt (le_max_left _ _) ht'.1,
        (hsub t' (hsub' (Ioc_subset_Icc_self ht'))).1.2⟩
      exact (hP t' (hsub' (Ioc_subset_Icc_self ht'))).2.1.mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem hmem)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ / 2, half_pos hδ, fun t' ht' ht'ab ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at ht'
  rcases le_total t' t with h | h
  · exact hleft ⟨max_le ht'ab.1 (by linarith), h⟩
  · exact hright ⟨h, le_min ht'ab.2 (by linarith)⟩

end Langlands.Geometry.Ehresmann
