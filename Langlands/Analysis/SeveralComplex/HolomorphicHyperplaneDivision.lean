import Langlands.Analysis.SeveralComplex.LineDerivative
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Holomorphic division by affine hyperplane factors -/

noncomputable section

open Complex Filter Metric Set
open scoped Real Topology

set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

open Classical in
/-- The quotient by `ℓ x - c`, with the directional derivative as its extension
at `ℓ x = c` when `ℓ v = 1`. -/
def affineHyperplaneQuotient (ℓ : E →L[ℂ] ℂ) (c : ℂ) (v : E) (f : E → F) (x : E) : F :=
  if ℓ x = c then fderiv ℂ f x v else (ℓ x - c)⁻¹ • f x

/-- Multiplication recovers the original function on a domain where it vanishes
on the hyperplane. -/
theorem smul_affineHyperplaneQuotient {U : Set E} {ℓ : E →L[ℂ] ℂ} {c : ℂ}
    {f : E → F} (hzero : ∀ x ∈ U, ℓ x = c → f x = 0) (v : E) {x : E} (hx : x ∈ U) :
    (ℓ x - c) • affineHyperplaneQuotient ℓ c v f x = f x := by
  by_cases he : ℓ x = c
  · simp [he, hzero x hx he]
  · simp [affineHyperplaneQuotient, he, smul_inv_smul₀ (sub_ne_zero.mpr he)]

variable [FiniteDimensional ℂ E] [CompleteSpace F]

/-- A holomorphic function that vanishes on an affine hyperplane admits a
holomorphic quotient by its defining form. -/
theorem differentiableOn_affineHyperplaneQuotient {U : Set E} (hU : IsOpen U)
    {ℓ : E →L[ℂ] ℂ} {c : ℂ} {v : E} (hv : ℓ v = 1) {f : E → F}
    (hf : DifferentiableOn ℂ f U) (hzero : ∀ x ∈ U, ℓ x = c → f x = 0) :
    DifferentiableOn ℂ (affineHyperplaneQuotient ℓ c v f) U := by
  intro x hx
  by_cases hxc : ℓ x = c
  swap
  · have hraw : DifferentiableAt ℂ (fun y => (ℓ y - c)⁻¹ • f y) x :=
      ((ℓ.differentiableAt.sub_const c).inv (sub_ne_zero.mpr hxc)).smul
        (hf.differentiableAt (hU.mem_nhds hx))
    refine (hraw.congr_of_eventuallyEq ?_).differentiableWithinAt
    have hne : ∀ᶠ y in 𝓝 x, ℓ y ≠ c :=
      (isOpen_ne_fun ℓ.continuous continuous_const).mem_nhds hxc
    filter_upwards [hne] with y hy
    simp [affineHyperplaneQuotient, hy]
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU x hx
  let r : ℝ := R / (2 * (‖v‖ + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrv : r * ‖v‖ < R / 2 := by
    dsimp [r]
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [norm_nonneg v]
  let W := ball x (R / 2) ∩ {y : E | ‖ℓ y - c‖ < r}
  have hW : IsOpen W := isOpen_ball.inter
    (isOpen_lt (ℓ.continuous.sub continuous_const).norm continuous_const)
  have hxW : x ∈ W := ⟨mem_ball_self (half_pos hR), by simpa [hxc] using hr⟩
  let shift (y : E) (t : ℂ) := y + t • v
  let den (y : E) (t : ℂ) := ℓ y - c + t
  have hden (y : E) (t : ℂ) : ℓ (shift y t) - c = den y t := by
    simp only [shift, den, map_add, map_smul, hv, smul_eq_mul, mul_one]
    ring
  have hdisc (y : E) (hy : y ∈ W) (t : ℂ) (ht : ‖t‖ ≤ r) : shift y t ∈ U := by
    apply hRU
    have hy' : dist y x < R / 2 := mem_ball.mp hy.1
    have ht' := mul_le_mul_of_nonneg_right ht (norm_nonneg v)
    rw [mem_ball]
    calc
      dist (shift y t) x ≤ dist (shift y t) y + dist y x := dist_triangle _ _ _
      _ = ‖t‖ * ‖v‖ + dist y x := by
        dsimp only [shift]
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
      _ < R := by linarith
  have hcircle (t : ℂ) (ht : t ∈ sphere (0 : ℂ) |r|) : ‖t‖ = r := by
    simpa only [mem_sphere, dist_zero_right, abs_of_pos hr] using ht
  have hden_ne (y : E) (hy : y ∈ W) (t : ℂ) (ht : t ∈ sphere (0 : ℂ) |r|) :
      den y t ≠ 0 := by
    intro h
    have ht' : t = -(ℓ y - c) := eq_neg_of_add_eq_zero_right h
    have hnorm := hcircle t ht
    rw [ht', norm_neg] at hnorm
    exact (show ‖ℓ y - c‖ < r from hy.2).ne hnorm
  let G (y : E) (t : ℂ) := (den y t)⁻¹ • f (shift y t)
  have hmean : DifferentiableOn ℂ (fun y => Real.circleAverage (G y) 0 r) W := by
    simp_rw [Real.circleAverage_eq_circleIntegral hr.ne', sub_zero]
    refine DifferentiableOn.const_smul
      (differentiableOn_circleIntegral_of_continuousOn hW ?_ ?_) _
    · have hshift : Continuous (Function.uncurry shift) := by
        change Continuous (fun p : E × ℂ => p.1 + p.2 • v)
        fun_prop
      have hdenC : Continuous (Function.uncurry den) := by
        change Continuous (fun p : E × ℂ => ℓ p.1 - c + p.2)
        exact ((ℓ.continuous.comp continuous_fst).sub continuous_const).add continuous_snd
      refine ((continuous_snd.continuousOn.inv₀ fun p hp => ?_).smul
        ((hdenC.continuousOn.inv₀ fun p hp => hden_ne p.1 hp.1 p.2 hp.2).smul
          (hf.continuousOn.comp hshift.continuousOn fun p hp =>
            hdisc p.1 hp.1 p.2 (hcircle p.2 hp.2).le)))
      exact ne_of_mem_sphere hp.2 (abs_pos.mpr hr.ne').ne'
    · intro t ht
      refine DifferentiableOn.const_smul ?_ _
      have hd : Differentiable ℂ (fun y => den y t) :=
        (ℓ.differentiable.sub_const c).add_const t
      exact (hd.differentiableOn.inv (fun y hy => hden_ne y hy t ht)).smul
        (hf.comp (by fun_prop) fun y hy => hdisc y hy t (hcircle t ht).le)
  have heq : EqOn (affineHyperplaneQuotient ℓ c v f) (fun y => Real.circleAverage (G y) 0 r) W := by
    intro y hy
    let a := c - ℓ y
    let ψ (t : ℂ) := f (shift y t)
    have ha : a ∈ ball (0 : ℂ) r := by
      simpa only [a, mem_ball, dist_zero_right, norm_sub_rev] using (show ‖ℓ y - c‖ < r from hy.2)
    have hψ : DifferentiableOn ℂ ψ (closedBall 0 r) :=
      hf.comp (by fun_prop) fun t ht => hdisc y hy t (by simpa using ht)
    have hψa : ψ a = 0 := by
      refine hzero _ (hdisc y hy a (by simpa using ball_subset_closedBall ha)) ?_
      apply sub_eq_zero.mp
      rw [hden]
      simp [den, a]
    have hq : DifferentiableOn ℂ (dslope ψ a) (closedBall 0 r) :=
      (Complex.differentiableOn_dslope
        (mem_of_superset (isOpen_ball.mem_nhds ha) ball_subset_closedBall)).mpr hψ
    have hq_eq (t : ℂ) : den y t • dslope ψ a t = ψ t := by
      rw [show den y t = t - a by dsimp [a, den]; ring]
      exact sub_smul_dslope_of_zero hψa t
    have havg : Real.circleAverage (G y) 0 r = Real.circleAverage (dslope ψ a) 0 r := by
      apply Real.circleAverage_congr_sphere
      intro t ht
      change (den y t)⁻¹ • ψ t = dslope ψ a t
      rw [← hq_eq t, inv_smul_smul₀ (hden_ne y hy t ht)]
    change affineHyperplaneQuotient ℓ c v f y = Real.circleAverage (G y) 0 r
    rw [havg, DiffContOnCl.circleAverage]
    · by_cases hyc : ℓ y = c
      · have hyU : y ∈ U := by simpa [shift] using hdisc y hy 0 (by simpa using hr.le)
        rw [affineHyperplaneQuotient, ite_eq_left hyc, show a = 0 from sub_eq_zero.mpr hyc.symm,
          dslope_same]
        exact (hasDerivAt_comp_line (hf.differentiableAt (hU.mem_nhds hyU)) (v := v)).deriv.symm
      · have h := hq_eq 0
        change (ℓ y - c + 0) • dslope ψ a 0 = f (y + (0 : ℂ) • v) at h
        simp only [add_zero, zero_smul] at h
        rw [affineHyperplaneQuotient, ite_eq_right hyc, ← h, inv_smul_smul₀ (sub_ne_zero.mpr hyc)]
    · rw [abs_of_pos hr]
      exact (hq.mono closure_ball_subset_closedBall).diffContOnCl
  exact ((hmean.congr heq).differentiableAt (hW.mem_nhds hxW)).differentiableWithinAt

/-- Vanishing on a finite family of affine hyperplanes gives division by the
product of their forms. For each distinct pair, the first form has a nonzero
direction tangent to the second hyperplane. -/
theorem exists_differentiableOn_smul_eq_of_vanishes_on_hyperplanes {ι : Type*}
    (S : Finset ι) (ℓ : ι → E →L[ℂ] ℂ) (c : ι → ℂ) {U : Set E} (hU : IsOpen U)
    {f : E → F} (hf : DifferentiableOn ℂ f U) (hne : ∀ i ∈ S, ℓ i ≠ 0)
    (htangent : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃ w, ℓ i w = 1 ∧ ℓ j w = 0)
    (hzero : ∀ i ∈ S, ∀ x ∈ U, ℓ i x = c i → f x = 0) :
    ∃ q : E → F, DifferentiableOn ℂ q U ∧
      ∀ x ∈ U, (∏ i ∈ S, (ℓ i x - c i)) • q x = f x := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => exact ⟨f, hf, by simp⟩
  | insert i S hi ih =>
    have hi' : i ∈ insert i S := Finset.mem_insert_self i S
    obtain ⟨u, hu⟩ : ∃ u, ℓ i u ≠ 0 := by
      by_contra! h
      exact hne i hi' (ContinuousLinearMap.ext h)
    let v := (ℓ i u)⁻¹ • u
    have hv : ℓ i v = 1 := by simp [v, hu, smul_eq_mul]
    let g := affineHyperplaneQuotient (ℓ i) (c i) v f
    have hg : DifferentiableOn ℂ g U :=
      differentiableOn_affineHyperplaneQuotient hU hv hf (hzero i hi')
    have hgeq (x : E) (hx : x ∈ U) : (ℓ i x - c i) • g x = f x :=
      smul_affineHyperplaneQuotient (hzero i hi') v hx
    have hgzero (j : ι) (hj : j ∈ S) (x : E) (hx : x ∈ U) (hxj : ℓ j x = c j) :
        g x = 0 := by
      have hj' : j ∈ insert i S := Finset.mem_insert_of_mem hj
      by_cases hxi : ℓ i x = c i
      swap
      · exact (smul_eq_zero_iff_right (sub_ne_zero.mpr hxi)).mp
          ((hgeq x hx).trans (hzero j hj' x hx hxj))
      obtain ⟨w, hwi, hwj⟩ :=
        htangent i hi' j hj' (fun h => hi (h ▸ hj))
      let γ (t : ℂ) := x + t • w
      have hγ : Tendsto γ (𝓝 (0 : ℂ)) (𝓝 x) := by
        have hc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
        simpa [γ] using hc.continuousAt.tendsto (x := (0 : ℂ))
      have hlim : Tendsto (fun t => g (γ t)) (𝓝[≠] (0 : ℂ)) (𝓝 (g x)) :=
        ((hg.continuousOn.continuousAt (hU.mem_nhds hx)).tendsto.comp hγ).mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds ?_
      filter_upwards [nhdsWithin_le_nhds (hγ.eventually (hU.mem_nhds hx)), self_mem_nhdsWithin]
        with t ht htne
      have hit : ℓ i (γ t) - c i = t := by simp [γ, hwi, hxi, smul_eq_mul]
      have hjt : ℓ j (γ t) = c j := by simp [γ, hwj, hxj, smul_eq_mul]
      have hz := (hgeq (γ t) ht).trans (hzero j hj' (γ t) ht hjt)
      rw [hit] at hz
      exact (smul_eq_zero_iff_right htne).mp hz
    obtain ⟨q, hq, hqeq⟩ := ih hg
      (fun j hj => hne j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk => htangent j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
      hgzero
    refine ⟨q, hq, fun x hx => ?_⟩
    rw [Finset.prod_insert hi, mul_smul, hqeq x hx, hgeq x hx]

end Langlands.Analysis.SeveralComplex
