import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville

/-! # The regular part of a holomorphic function on the punctured plane

A function `φ` holomorphic on `ℂ \ {0}` is the sum of an entire function, its regular part
`regPart φ`, and a function tending to `0` at infinity, its principal part `φ - regPart φ`. The
regular part is the Cauchy integral `x ↦ (2πi)⁻¹ ∮_{|ζ| = R} φ ζ / (ζ - x)` over any circle of
radius `R > ‖x‖`; for `|x| > r > 0` the principal part is
`-(2πi)⁻¹ ∮_{|ζ| = r} φ ζ / (ζ - x)` (the Laurent decomposition, without Laurent coefficients). -/

noncomputable section

open Complex Metric Set Filter
open scoped Real Topology

namespace Langlands.ComplexAnalysis.RegularPart

/-- The Cauchy integral `(2πi)⁻¹ ∮_{|ζ| = R} φ ζ / (ζ - x)` over the circle of radius `R`
about `0`. -/
def regPartR (φ : ℂ → ℂ) (R : ℝ) (x : ℂ) : ℂ :=
  (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(0, R), (ζ - x)⁻¹ • φ ζ

/-- The regular part of `φ` at `x`: the Cauchy integral of `φ` over the circle of radius
`‖x‖ + 1` about `0`. For `φ` holomorphic on `ℂ \ {0}` any radius `R > ‖x‖` gives the same value
(`regPart_eq_regPartR`). -/
def regPart (φ : ℂ → ℂ) (x : ℂ) : ℂ :=
  regPartR φ (‖x‖ + 1) x

variable {φ ψ : ℂ → ℂ}

theorem regPartR_congr {R : ℝ} (hR : 0 ≤ R) (h : EqOn φ ψ (sphere 0 R)) (x : ℂ) :
    regPartR φ R x = regPartR ψ R x := by
  unfold regPartR
  rw [circleIntegral.integral_congr (g := fun ζ => (ζ - x)⁻¹ • ψ ζ) hR
    (fun ζ hζ => by simp only [h hζ])]

theorem regPart_congr (h : EqOn φ ψ {0}ᶜ) : regPart φ = regPart ψ := by
  funext x
  refine regPartR_congr (by positivity) (fun ζ hζ => h ?_) x
  have : ‖ζ‖ = ‖x‖ + 1 := by simpa using hζ
  intro h0
  rw [mem_singleton_iff.1 h0, norm_zero] at this
  linarith [norm_nonneg x]

theorem mem_compl_zero_of_mem_sphere {ζ : ℂ} {R : ℝ} (hR : 0 < R) (hζ : ζ ∈ sphere (0 : ℂ) R) :
    ζ ∈ ({0}ᶜ : Set ℂ) := by
  intro h0
  rw [mem_singleton_iff.1 h0, mem_sphere, dist_self] at hζ
  exact hR.ne hζ

theorem differentiableAt_cauchyKernel (hφ : DifferentiableOn ℂ φ {0}ᶜ) {x ζ : ℂ} (hζ : ζ ≠ 0)
    (hx : ζ ≠ x) : DifferentiableAt ℂ (fun ζ => (ζ - x)⁻¹ • φ ζ) ζ :=
  ((differentiableAt_id.sub_const x).inv (sub_ne_zero.2 hx)).smul
    (hφ.differentiableAt (isOpen_compl_singleton.mem_nhds hζ))

theorem circleIntegrable_cauchyKernel (hφ : DifferentiableOn ℂ φ {0}ᶜ) {x : ℂ} {R : ℝ}
    (hR : 0 < R) (hx : ‖x‖ ≠ R) : CircleIntegrable (fun ζ => (ζ - x)⁻¹ • φ ζ) 0 R := by
  refine ContinuousOn.circleIntegrable hR.le fun ζ hζ => ?_
  have hζR : ‖ζ‖ = R := by simpa using hζ
  refine (differentiableAt_cauchyKernel hφ (mem_compl_zero_of_mem_sphere hR hζ) ?_).continuousAt
    |>.continuousWithinAt
  rintro rfl
  exact hx hζR

/-- Cauchy's theorem on an annulus: for `φ` holomorphic on `ℂ \ {0}`, the Cauchy integral does not
depend on the radius `R > ‖x‖`. -/
theorem regPartR_eq (hφ : DifferentiableOn ℂ φ {0}ᶜ) {x : ℂ} {r R : ℝ} (hr : ‖x‖ < r)
    (hrR : r ≤ R) : regPartR φ R x = regPartR φ r x := by
  have h0 : 0 < r := (norm_nonneg x).trans_lt hr
  have key : ∀ ζ : ℂ, r ≤ ‖ζ‖ → DifferentiableAt ℂ (fun ζ => (ζ - x)⁻¹ • φ ζ) ζ := by
    intro ζ hζ
    refine differentiableAt_cauchyKernel hφ ?_ ?_
    · rintro rfl
      rw [norm_zero] at hζ
      linarith
    · rintro rfl
      linarith
  unfold regPartR
  congr 1
  refine circleIntegral_eq_of_differentiable_on_annulus_off_countable h0 hrR countable_empty
    (fun ζ hζ => ?_) (fun ζ hζ => ?_)
  · have : r ≤ ‖ζ‖ := by simpa using hζ.2
    exact (key ζ this).continuousAt.continuousWithinAt
  · have : r < ‖ζ‖ := by simpa using hζ.1.2
    exact key ζ this.le

theorem regPart_eq_regPartR (hφ : DifferentiableOn ℂ φ {0}ᶜ) {x : ℂ} {R : ℝ} (hR : ‖x‖ < R) :
    regPart φ x = regPartR φ R x := by
  unfold regPart
  rcases le_total (‖x‖ + 1) R with h | h
  · exact (regPartR_eq hφ (by linarith) h).symm
  · exact regPartR_eq hφ hR h

/-- The regular part of a function holomorphic on `ℂ \ {0}` is entire. -/
theorem differentiable_regPart (hφ : DifferentiableOn ℂ φ {0}ᶜ) : Differentiable ℂ (regPart φ) := by
  intro x₀
  set R := ‖x₀‖ + 1
  have hR : 0 < R := by positivity
  have heq : regPartR φ R =ᶠ[𝓝 x₀] regPart φ := by
    filter_upwards [isOpen_ball.mem_nhds (show x₀ ∈ ball (0 : ℂ) R by simp [R])] with x hx
    exact (regPart_eq_regPartR hφ (by simpa using hx)).symm
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq.symm
  unfold regPartR
  have hint : CircleIntegrable φ 0 R := by
    refine ContinuousOn.circleIntegrable hR.le fun ζ hζ => ?_
    exact (hφ.differentiableAt (isOpen_compl_singleton.mem_nhds
      (mem_compl_zero_of_mem_sphere hR hζ))).continuousAt.continuousWithinAt
  have hw : x₀ ∉ sphere (0 : ℂ) |R| := by
    rw [mem_sphere, dist_zero_right, abs_of_pos hR]
    simp [R]
  exact (hasDerivAt_circleIntegral_sub_inv_smul hint hw).differentiableAt.const_smul
    ((2 * π * I : ℂ)⁻¹)

/-- The principal part as a Cauchy integral over a small circle: for `φ` holomorphic on `ℂ \ {0}`
and `0 < r < ‖x‖`,
`φ x - regPart φ x = -(2πi)⁻¹ ∮_{|ζ| = r} φ ζ / (ζ - x)`. -/
theorem sub_regPart_eq (hφ : DifferentiableOn ℂ φ {0}ᶜ) {x : ℂ} {r : ℝ} (hr0 : 0 < r)
    (hrx : r < ‖x‖) :
    φ x - regPart φ x = -((2 * π * I : ℂ)⁻¹ • ∮ ζ in C(0, r), (ζ - x)⁻¹ • φ ζ) := by
  set R := ‖x‖ + 1 with hRdef
  have hxR : ‖x‖ < R := by linarith
  have hR : 0 < R := by linarith
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hrx
    linarith
  have hd : ∀ ζ : ℂ, ζ ≠ 0 → DifferentiableAt ℂ φ ζ := fun ζ hζ =>
    hφ.differentiableAt (isOpen_compl_singleton.mem_nhds hζ)
  set F : ℂ → ℂ := dslope φ x
  have hcF : ContinuousOn F (closedBall 0 R \ ball 0 r) := by
    intro ζ hζ
    have hζr : r ≤ ‖ζ‖ := by simpa using hζ.2
    have hζ0 : ζ ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hζr
      linarith
    by_cases hζx : ζ = x
    · subst hζx
      exact (continuousAt_dslope_same.2 (hd _ hζ0)).continuousWithinAt
    · exact ((differentiableAt_dslope_of_ne hζx).2 (hd ζ hζ0)).continuousAt.continuousWithinAt
  have hdF : ∀ ζ ∈ (ball 0 R \ closedBall 0 r) \ {x}, DifferentiableAt ℂ F ζ := by
    intro ζ hζ
    have hζr : r < ‖ζ‖ := by simpa using hζ.1.2
    have hζ0 : ζ ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hζr
      linarith
    exact (differentiableAt_dslope_of_ne hζ.2).2 (hd ζ hζ0)
  have HI := circleIntegral_eq_of_differentiable_on_annulus_off_countable hr0 (by linarith)
    (countable_singleton x) hcF hdF
  -- `F` on a circle missing `x`
  have hFeq : ∀ ρ : ℝ, 0 < ρ → ρ ≠ ‖x‖ → EqOn F (fun ζ => (ζ - x)⁻¹ • φ ζ - (ζ - x)⁻¹ • φ x)
      (sphere 0 ρ) := by
    intro ρ hρ hρx ζ hζ
    have hζx : ζ ≠ x := by
      rintro rfl
      exact hρx (show ‖ζ‖ = ρ by simpa using hζ).symm
    simp only [F, dslope_of_ne _ hζx, slope_def_module, smul_sub]
  have hint2 : ∀ ρ : ℝ, 0 < ρ → ρ ≠ ‖x‖ →
      CircleIntegrable (fun ζ => (ζ - x)⁻¹ • φ x) 0 ρ := by
    intro ρ hρ hρx
    refine ContinuousOn.circleIntegrable hρ.le fun ζ hζ => ?_
    have hζx : ζ - x ≠ 0 := by
      rw [sub_ne_zero]
      rintro rfl
      exact hρx (show ‖ζ‖ = ρ by simpa using hζ).symm
    exact (((continuous_id.sub continuous_const).continuousAt).inv₀ hζx).smul
      continuousAt_const |>.continuousWithinAt
  have hIR : (∮ ζ in C(0, R), F ζ) =
      (∮ ζ in C(0, R), (ζ - x)⁻¹ • φ ζ) - (2 * π * I) • φ x := by
    rw [circleIntegral.integral_congr hR.le (hFeq R hR hxR.ne'),
      circleIntegral.integral_sub (circleIntegrable_cauchyKernel hφ hR hxR.ne)
        (hint2 R hR hxR.ne'),
      circleIntegral.integral_smul_const, circleIntegral.integral_sub_inv_of_mem_ball
        (show x ∈ ball (0 : ℂ) R by simpa using hxR)]
  have hzero : (∮ ζ in C(0, r), (ζ - x)⁻¹) = 0 := by
    refine circleIntegral_eq_zero_of_differentiable_on_off_countable hr0.le countable_empty
      (fun ζ hζ => ?_) (fun ζ hζ => ?_)
    · have hζx : ζ - x ≠ 0 := by
        rw [sub_ne_zero]
        rintro rfl
        have : ‖ζ‖ ≤ r := by simpa using hζ
        linarith
      exact ((continuous_id.sub continuous_const).continuousAt.inv₀ hζx).continuousWithinAt
    · have hζx : ζ - x ≠ 0 := by
        rw [sub_ne_zero]
        rintro rfl
        have : ‖ζ‖ < r := by simpa using hζ.1
        linarith
      exact (differentiableAt_id.sub_const x).inv hζx
  have hIr : (∮ ζ in C(0, r), F ζ) = ∮ ζ in C(0, r), (ζ - x)⁻¹ • φ ζ := by
    rw [circleIntegral.integral_congr hr0.le (hFeq r hr0 hrx.ne),
      circleIntegral.integral_sub (circleIntegrable_cauchyKernel hφ hr0 hrx.ne')
        (hint2 r hr0 hrx.ne),
      circleIntegral.integral_smul_const, hzero, zero_smul, sub_zero]
  rw [hIR, hIr] at HI
  have h2pi : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  unfold regPart regPartR
  rw [← hRdef, show (∮ ζ in C(0, R), (ζ - x)⁻¹ • φ ζ) =
    (∮ ζ in C(0, r), (ζ - x)⁻¹ • φ ζ) + (2 * π * I) • φ x by rw [← HI]; ring]
  simp only [smul_eq_mul]
  field_simp
  ring

/-- For `φ` holomorphic on `ℂ \ {0}` and `0 < r < ‖x‖`, the principal part at `x` is bounded by
`r * C / (‖x‖ - r)` when `‖φ‖ ≤ C` on the circle of radius `r`. -/
theorem norm_sub_regPart_le (hφ : DifferentiableOn ℂ φ {0}ᶜ) {x : ℂ} {r C : ℝ} (hr0 : 0 < r)
    (hrx : r < ‖x‖) (hC : ∀ ζ ∈ sphere (0 : ℂ) r, ‖φ ζ‖ ≤ C) :
    ‖φ x - regPart φ x‖ ≤ r * (C / (‖x‖ - r)) := by
  rw [sub_regPart_eq hφ hr0 hrx, norm_neg]
  refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr0.le fun ζ hζ => ?_
  rw [norm_smul, norm_inv, ← div_eq_inv_mul]
  have hζr : ‖ζ‖ = r := by simpa using hζ
  have h1 : ‖x‖ - r ≤ ‖ζ - x‖ := by
    have := norm_sub_norm_le x ζ
    rw [norm_sub_rev] at this
    linarith
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC ζ hζ)
  exact div_le_div₀ hC0 (hC ζ hζ) (by linarith) h1

/-- Riemann's removable singularity theorem in the form needed here: if `φ` is holomorphic on
`ℂ \ {0}` and bounded on `0 < |ζ| < ε` for some `ε > 0`, it equals its regular part on
`ℂ \ {0}`. -/
theorem regPart_eq_self_of_bounded (hφ : DifferentiableOn ℂ φ {0}ᶜ) {C ε : ℝ} (hε : 0 < ε)
    (hC : ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ < ε → ‖φ ζ‖ ≤ C) {x : ℂ} (hx : x ≠ 0) : regPart φ x = φ x := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hlim : Tendsto (fun r : ℝ => r * (C / (‖x‖ - r))) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun r : ℝ => r * (C / (‖x‖ - r))) (𝓝 0) (𝓝 (0 * (C / (‖x‖ - 0)))) :=
      (continuous_id.tendsto 0).mul
        (tendsto_const_nhds.div (tendsto_const_nhds.sub (continuous_id.tendsto 0))
          (by simpa using hxpos.ne'))
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖φ x - regPart φ x‖ ≤ r * (C / (‖x‖ - r)) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hε hxpos)] with r hr
    refine norm_sub_regPart_le hφ hr.1 (hr.2.trans_le (min_le_right _ _)) fun ζ hζ => ?_
    have hζr : ‖ζ‖ = r := by simpa using hζ
    exact hC ζ (mem_compl_zero_of_mem_sphere hr.1 hζ) (hζr ▸ hr.2.trans_le (min_le_left _ _))
  have := ge_of_tendsto hlim hev
  rw [← sub_eq_zero, ← norm_le_zero_iff, norm_sub_rev]
  exact this

/-- For `φ` holomorphic on `ℂ \ {0}`, the principal part tends to `0` at infinity. -/
theorem tendsto_sub_regPart (hφ : DifferentiableOn ℂ φ {0}ᶜ) :
    Tendsto (fun x => φ x - regPart φ x) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn
    (hφ.continuousOn.mono fun ζ hζ => mem_compl_zero_of_mem_sphere one_pos hζ)
  have hnorm := tendsto_norm_cocompact_atTop (E := ℂ)
  refine squeeze_zero_norm' (a := fun x : ℂ => 1 * (C / (‖x‖ - 1))) ?_ ?_
  · filter_upwards [hnorm.eventually (eventually_gt_atTop 1)] with x hx
    exact norm_sub_regPart_le hφ one_pos hx hC
  · rw [show (0 : ℝ) = 1 * 0 by simp]
    exact tendsto_const_nhds.mul
      (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ (-1) hnorm))

/-- Uniqueness of the decomposition: for `φ` holomorphic on `ℂ \ {0}`, an entire function `h` with
`φ - h → 0` at infinity is the regular part of `φ` (Liouville's theorem). -/
theorem regPart_eq_of_tendsto (hφ : DifferentiableOn ℂ φ {0}ᶜ) {h : ℂ → ℂ}
    (hh : Differentiable ℂ h) (hlim : Tendsto (fun x => φ x - h x) (cocompact ℂ) (𝓝 0)) :
    regPart φ = h := by
  have hd : Differentiable ℂ (fun x => regPart φ x - h x) := (differentiable_regPart hφ).sub hh
  have ht : Tendsto (fun x => regPart φ x - h x) (cocompact ℂ) (𝓝 0) := by
    have := hlim.sub (tendsto_sub_regPart hφ)
    rw [sub_zero] at this
    exact this.congr fun x => by ring
  have hc := hd.eq_const_of_tendsto_cocompact ht
  funext x
  have := congrFun hc x
  simpa [sub_eq_zero] using this

/-- An entire function is its own regular part. -/
theorem regPart_of_differentiable (hφ : Differentiable ℂ φ) : regPart φ = φ :=
  regPart_eq_of_tendsto hφ.differentiableOn hφ (by simp)

/-- If `φ` agrees on `ℂ \ {0}` with an entire function `ψ`, then `regPart φ = ψ`. -/
theorem regPart_eq_of_eqOn (hψ : Differentiable ℂ ψ) (h : EqOn φ ψ {0}ᶜ) : regPart φ = ψ := by
  rw [regPart_congr h, regPart_of_differentiable hψ]

theorem regPart_add (hφ : DifferentiableOn ℂ φ {0}ᶜ) (hψ : DifferentiableOn ℂ ψ {0}ᶜ) :
    regPart (fun x => φ x + ψ x) = fun x => regPart φ x + regPart ψ x := by
  refine regPart_eq_of_tendsto (hφ.fun_add hψ)
    ((differentiable_regPart hφ).add (differentiable_regPart hψ)) ?_
  have := (tendsto_sub_regPart hφ).add (tendsto_sub_regPart hψ)
  rw [add_zero] at this
  exact this.congr fun x => by ring

theorem regPart_const_mul (c : ℂ) (hφ : DifferentiableOn ℂ φ {0}ᶜ) :
    regPart (fun x => c * φ x) = fun x => c * regPart φ x := by
  refine regPart_eq_of_tendsto (hφ.const_mul c) ((differentiable_regPart hφ).const_mul c) ?_
  have := (tendsto_sub_regPart hφ).const_mul c
  rw [mul_zero] at this
  exact this.congr fun x => by ring

theorem regPart_neg (hφ : DifferentiableOn ℂ φ {0}ᶜ) :
    regPart (fun x => -φ x) = fun x => -regPart φ x := by
  have := regPart_const_mul (-1) hφ
  simpa using this

theorem regPart_sub (hφ : DifferentiableOn ℂ φ {0}ᶜ) (hψ : DifferentiableOn ℂ ψ {0}ᶜ) :
    regPart (fun x => φ x - ψ x) = fun x => regPart φ x - regPart ψ x := by
  refine regPart_eq_of_tendsto (hφ.fun_sub hψ)
    ((differentiable_regPart hφ).sub (differentiable_regPart hψ)) ?_
  have := (tendsto_sub_regPart hφ).sub (tendsto_sub_regPart hψ)
  rw [sub_zero] at this
  exact this.congr fun x => by ring

theorem regPart_zero : regPart (fun _ => (0 : ℂ)) = fun _ => 0 :=
  regPart_of_differentiable (differentiable_const 0)

theorem regPart_finset_sum {ι : Type*} (s : Finset ι) {φ : ι → ℂ → ℂ}
    (hφ : ∀ i ∈ s, DifferentiableOn ℂ (φ i) {0}ᶜ) :
    regPart (fun x => ∑ i ∈ s, φ i x) = fun x => ∑ i ∈ s, regPart (φ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using regPart_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hs : DifferentiableOn ℂ (fun x => ∑ i ∈ s, φ i x) {0}ᶜ :=
      DifferentiableOn.fun_sum fun i hi => hφ i (Finset.mem_insert_of_mem hi)
    rw [regPart_add (hφ a (Finset.mem_insert_self a s)) hs, ih fun i hi =>
      hφ i (Finset.mem_insert_of_mem hi)]

/-- Scaling the variable: `regPart (φ ∘ (c * ·)) = regPart φ ∘ (c * ·)` for `c ≠ 0` and `φ`
holomorphic on `ℂ \ {0}`. -/
theorem regPart_comp_mul (hφ : DifferentiableOn ℂ φ {0}ᶜ) {c : ℂ} (hc : c ≠ 0) :
    regPart (fun t => φ (c * t)) = fun x => regPart φ (c * x) := by
  have hφc : DifferentiableOn ℂ (fun t => φ (c * t)) {0}ᶜ := by
    refine hφ.comp (differentiableOn_id.const_mul c) fun t ht => ?_
    simpa [hc] using ht
  refine regPart_eq_of_tendsto hφc
    ((differentiable_regPart hφ).comp (differentiable_id.const_mul c)) ?_
  exact (tendsto_sub_regPart hφ).comp (Filter.tendsto_cocompact_mul_left₀ hc)

end Langlands.ComplexAnalysis.RegularPart
