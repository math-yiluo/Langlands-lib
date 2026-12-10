import Langlands.Analysis.SeveralComplex.CartanCube.Cousin
import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Runge approximation on cubes by truncated Cauchy kernels

For `ζ` on a side of a rectangle and `w` strictly inside it there is a direction
`u ∈ {1, i, -1, -i}` with `re (u (ζ - w)) ≥ ρ > 0`. The *truncated kernel*
`truncKernel u T ζ w = (1 - exp (-T u (ζ - w))) / (ζ - w)` is an entire function of `w`, and it
differs from the Cauchy kernel `(ζ - w)⁻¹` by `exp (-T u (ζ - w)) / (ζ - w)`; for `‖u‖ = 1` and
`T > 0` this difference has norm at most `exp (-T ρ) / ρ` (`norm_inv_sub_sub_truncKernel_le`).

For functions with values in a complete complex normed space and a finite coordinate type `σ`,
replacing the Cauchy kernel on each side of the rectangle by the corresponding truncated kernel in
the Cauchy integral formula in one variable `z_j` gives an approximant that is holomorphic in all
values of `z_j` (`exists_approx_update_univ`). Doing this for every coordinate in turn approximates a
function holomorphic near a cube, uniformly on the cube, by entire functions
(`exists_differentiable_approx`); doing it once in the cut coordinate approximates a function
holomorphic near the slice of a cube, uniformly near the slice, by functions holomorphic near the
whole cube (`exists_approx_slice`). This is the form of the Runge approximation theorem used in
Cartan's theory of cubes (H. Cartan, *Séminaire* 1951/52, exposé 19; Gunning–Rossi, *Analytic
functions of several complex variables*, Ch. I.F); the truncated exponential kernel replaces the
classical pole-pushing argument. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex.CartanCube

open Complex Set MeasureTheory intervalIntegral Metric Filter
open scoped Interval Real Topology

/-! ### The truncated kernel -/

/-- The entire function `x ↦ (1 - exp (-x)) / x`, with value `1` at `0`. -/
def expKernelAux (x : ℂ) : ℂ := -dslope (fun y : ℂ => cexp (-y)) 0 x

theorem differentiable_expKernelAux : Differentiable ℂ expKernelAux := by
  have h : DifferentiableOn ℂ (dslope (fun y : ℂ => cexp (-y)) 0) univ :=
    (Complex.differentiableOn_dslope Filter.univ_mem).2
      (by fun_prop : Differentiable ℂ fun y : ℂ => cexp (-y)).differentiableOn
  intro x
  exact (h.differentiableAt Filter.univ_mem).neg

theorem expKernelAux_of_ne {x : ℂ} (hx : x ≠ 0) : expKernelAux x = (1 - cexp (-x)) / x := by
  rw [expKernelAux, dslope_of_ne _ hx, slope_def_field]
  simp only [neg_zero, Complex.exp_zero, sub_zero]
  rw [← neg_div, neg_sub]

/-- The Cauchy kernel truncated in the direction `u`: `(1 - exp (-T u (ζ - w))) / (ζ - w)`,
extended holomorphically to `w = ζ`. -/
def truncKernel (u : ℂ) (T : ℝ) (ζ w : ℂ) : ℂ := T * u * expKernelAux (T * u * (ζ - w))

theorem continuous_truncKernel (u : ℂ) (T : ℝ) :
    Continuous fun p : ℂ × ℂ => truncKernel u T p.1 p.2 :=
  continuous_const.mul (differentiable_expKernelAux.continuous.comp (by fun_prop))

theorem differentiable_truncKernel (u : ℂ) (T : ℝ) (ζ : ℂ) :
    Differentiable ℂ fun w => truncKernel u T ζ w :=
  (differentiable_const _).mul
    (differentiable_expKernelAux.comp (f := fun w : ℂ => (T : ℂ) * u * (ζ - w)) (by fun_prop))

/-- The truncated kernel approximates the Cauchy kernel: if `‖u‖ = 1`, `T > 0`, `ρ > 0` and
`re (u (ζ - w)) ≥ ρ`, then `‖(ζ - w)⁻¹ - truncKernel u T ζ w‖ ≤ exp (-T ρ) / ρ`. -/
theorem norm_inv_sub_sub_truncKernel_le {u ζ w : ℂ} {T ρ : ℝ} (hu : ‖u‖ = 1) (hT : 0 < T)
    (hρ : 0 < ρ) (h : ρ ≤ (u * (ζ - w)).re) :
    ‖(ζ - w)⁻¹ - truncKernel u T ζ w‖ ≤ Real.exp (-(T * ρ)) / ρ := by
  have hpos : 0 < (u * (ζ - w)).re := hρ.trans_le h
  have hne : ζ - w ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_re] at hpos; exact lt_irrefl _ hpos
  have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; exact zero_ne_one hu
  have hT0 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
  set x := (T : ℂ) * u * (ζ - w) with hx
  have hx0 : x ≠ 0 := mul_ne_zero (mul_ne_zero hT0 hu0) hne
  have hk : truncKernel u T ζ w = (1 - cexp (-x)) / (ζ - w) := by
    rw [truncKernel, ← hx, expKernelAux_of_ne hx0, hx]
    field_simp
  have hdiff : (ζ - w)⁻¹ - truncKernel u T ζ w = cexp (-x) / (ζ - w) := by
    rw [hk]; field_simp; ring
  rw [hdiff, norm_div, Complex.norm_exp]
  have hre : (-x).re = -(T * (u * (ζ - w)).re) := by
    rw [hx, neg_re, mul_assoc, re_ofReal_mul]
  have hnorm : ρ ≤ ‖ζ - w‖ := by
    calc ρ ≤ (u * (ζ - w)).re := h
      _ ≤ ‖u * (ζ - w)‖ := re_le_norm _
      _ = ‖ζ - w‖ := by rw [norm_mul, hu, one_mul]
  rw [hre]
  exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by nlinarith)) hρ hnorm

/-! ### Integrals of kernels along paths -/

variable {σ : Type*} [Fintype σ] [DecidableEq σ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Let `k : ℂ → ℂ → ℂ` be jointly continuous and entire in its second variable, `γ` a
continuous path on `[a, b]`, and `f` complex differentiable on `D`. If replacing the `j`-th
coordinate of any `z ∈ W` by a point `γ θ` of the path stays in `D`, then the integral
`∫ θ in a..b, k (γ θ) (z j) • f (update z j (γ θ))` is holomorphic in `z` on the open set `W`.
(Joint continuity of `k` is needed: without it the integrand can fail to be integrable for some
`z`, where the interval integral is defined as zero.) -/
theorem differentiableOn_kernelIntegral {D W : Set (σ → ℂ)} (hW : IsOpen W)
    {f : (σ → ℂ) → V} (hf : DifferentiableOn ℂ f D) (j : σ) {k : ℂ → ℂ → ℂ}
    (hk : Continuous fun p : ℂ × ℂ => k p.1 p.2) (hk' : ∀ ζ, Differentiable ℂ (k ζ))
    {γ : ℝ → ℂ} (hγ : Continuous γ) {a b : ℝ} (hab : a ≤ b)
    (hmem : ∀ z ∈ W, ∀ θ ∈ Icc a b, Function.update z j (γ θ) ∈ D) :
    DifferentiableOn ℂ
      (fun z => ∫ θ in a..b, k (γ θ) (z j) • f (Function.update z j (γ θ))) W := by
  refine differentiableOn_intervalIntegral_Icc hW hab ?_ ?_
  · have h1 : Continuous fun p : (σ → ℂ) × ℝ => k (γ p.2) (p.1 j) :=
      hk.comp ((hγ.comp continuous_snd).prodMk ((continuous_apply j).comp continuous_fst))
    have h2 : ContinuousOn (fun p : (σ → ℂ) × ℝ => f (Function.update p.1 j (γ p.2)))
        (W ×ˢ Icc a b) :=
      hf.continuousOn.comp (continuous_update_uncurry j hγ).continuousOn
        fun p hp => hmem p.1 hp.1 p.2 hp.2
    exact h1.continuousOn.smul h2
  · intro θ hθ
    have h1 : Differentiable ℂ fun z : σ → ℂ => k (γ θ) (z j) :=
      (hk' (γ θ)).comp (differentiable_apply j)
    have h2 : DifferentiableOn ℂ (fun z : σ → ℂ => f (Function.update z j (γ θ))) W :=
      hf.comp (differentiable_update j (γ θ)).differentiableOn fun z hz => hmem z hz θ hθ
    exact h1.differentiableOn.smul h2

omit [Fintype σ] in
/-- Let `γ` be a continuous path on `[a, b]` with `a ≤ b`, and suppose the hypotheses of
`norm_inv_sub_sub_truncKernel_le` hold along it: `‖u‖ = 1`, `T > 0`, `ρ > 0` and
`ρ ≤ re (u (γ θ - z_j))` for `θ ∈ [a, b]`. If `θ ↦ f (update z j (γ θ))` is continuous and
bounded by `M` on `[a, b]`, then the real interval integrals over `[a, b]` of the Cauchy-kernel
integrand and of the truncated-kernel integrand differ by at most
`exp (-T ρ) / ρ · M · (b - a)`, where `b - a` is the length of the parameter interval. -/
theorem norm_sideIntegral_sub_le {f : (σ → ℂ) → V} (j : σ) (z : σ → ℂ) {γ : ℝ → ℂ}
    (hγ : Continuous γ) {a b : ℝ} (hab : a ≤ b) {u : ℂ} (hu : ‖u‖ = 1) {T ρ M : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hdir : ∀ θ ∈ Icc a b, ρ ≤ (u * (γ θ - z j)).re)
    (hc : ContinuousOn (fun θ => f (Function.update z j (γ θ))) (Icc a b))
    (hM : ∀ θ ∈ Icc a b, ‖f (Function.update z j (γ θ))‖ ≤ M) :
    ‖(∫ θ in a..b, (γ θ - z j)⁻¹ • f (Function.update z j (γ θ))) -
        ∫ θ in a..b, truncKernel u T (γ θ) (z j) • f (Function.update z j (γ θ))‖ ≤
      Real.exp (-(T * ρ)) / ρ * M * (b - a) := by
  have hne : ∀ θ ∈ Icc a b, γ θ - z j ≠ 0 := by
    intro θ hθ h0
    have := hdir θ hθ
    rw [h0, mul_zero, zero_re] at this
    linarith
  have hi1 : IntervalIntegrable (fun θ => (γ θ - z j)⁻¹ • f (Function.update z j (γ θ)))
      volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact (ContinuousOn.inv₀ (hγ.sub continuous_const).continuousOn hne).smul hc
  have hi2 : IntervalIntegrable
      (fun θ => truncKernel u T (γ θ) (z j) • f (Function.update z j (γ θ))) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact ((continuous_truncKernel u T).comp (hγ.prodMk continuous_const)).continuousOn.smul hc
  rw [← integral_sub hi1 hi2]
  refine norm_intervalIntegral_le_of_le hab fun θ hθ => ?_
  rw [← sub_smul, norm_smul]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM θ hθ)
  exact mul_le_mul (norm_inv_sub_sub_truncKernel_le hu hT hρ (hdir θ hθ)) (hM θ hθ)
    (norm_nonneg _) (by positivity)

/-- The Cauchy integral in the variable `z_j` over the boundary of the rectangle with corners
`a`, `b`, with the kernel truncated on each side in the direction `u` given by the complex
conjugate of the side's outward unit normal: `u = i` on the bottom side, `u = -i` on the top,
`u = 1` on the right and `u = -1` on the left. -/
def rungeApprox (f : (σ → ℂ) → V) (j : σ) (a b : ℂ) (T : ℝ) (z : σ → ℂ) : V :=
  (2 * π * I)⁻¹ •
    ((∫ x : ℝ in a.re..b.re,
        truncKernel I T (x + a.im * I) (z j) • f (Function.update z j (x + a.im * I))) -
      (∫ x : ℝ in a.re..b.re,
        truncKernel (-I) T (x + b.im * I) (z j) • f (Function.update z j (x + b.im * I))) +
      I • (∫ y : ℝ in a.im..b.im,
        truncKernel 1 T (b.re + y * I) (z j) • f (Function.update z j (b.re + y * I))) -
      I • (∫ y : ℝ in a.im..b.im,
        truncKernel (-1) T (a.re + y * I) (z j) • f (Function.update z j (a.re + y * I))))

theorem differentiableOn_rungeApprox {D W : Set (σ → ℂ)} (hW : IsOpen W)
    {f : (σ → ℂ) → V} (hf : DifferentiableOn ℂ f D) (j : σ) {a b : ℂ} (T : ℝ)
    (hab : a.re ≤ b.re) (hab' : a.im ≤ b.im)
    (hmem : ∀ z ∈ W, ∀ ζ ∈ rectBoundary a b, Function.update z j ζ ∈ D) :
    DifferentiableOn ℂ (rungeApprox f j a b T) W := by
  have hb : ∀ x ∈ Icc a.re b.re, ((x : ℂ) + a.im * I) ∈ rectBoundary a b := fun x hx =>
    Or.inl (Or.inl (Or.inl ⟨x, Icc_subset_uIcc hx, rfl⟩))
  have ht : ∀ x ∈ Icc a.re b.re, ((x : ℂ) + b.im * I) ∈ rectBoundary a b := fun x hx =>
    Or.inl (Or.inl (Or.inr ⟨x, Icc_subset_uIcc hx, rfl⟩))
  have hr : ∀ y ∈ Icc a.im b.im, ((b.re : ℂ) + y * I) ∈ rectBoundary a b := fun y hy =>
    Or.inl (Or.inr ⟨y, Icc_subset_uIcc hy, rfl⟩)
  have hl : ∀ y ∈ Icc a.im b.im, ((a.re : ℂ) + y * I) ∈ rectBoundary a b := fun y hy =>
    Or.inr ⟨y, Icc_subset_uIcc hy, rfl⟩
  refine DifferentiableOn.const_smul (((DifferentiableOn.sub ?_ ?_).add ?_).sub ?_) _
  · exact differentiableOn_kernelIntegral hW hf j (continuous_truncKernel _ T)
      (differentiable_truncKernel _ T) (by fun_prop) hab fun z hz x hx => hmem z hz _ (hb x hx)
  · exact differentiableOn_kernelIntegral hW hf j (continuous_truncKernel _ T)
      (differentiable_truncKernel _ T) (by fun_prop) hab fun z hz x hx => hmem z hz _ (ht x hx)
  · exact (differentiableOn_kernelIntegral hW hf j (continuous_truncKernel _ T)
      (differentiable_truncKernel _ T) (by fun_prop) hab' fun z hz y hy =>
        hmem z hz _ (hr y hy)).const_smul I
  · exact (differentiableOn_kernelIntegral hW hf j (continuous_truncKernel _ T)
      (differentiable_truncKernel _ T) (by fun_prop) hab' fun z hz y hy =>
        hmem z hz _ (hl y hy)).const_smul I

omit [Fintype σ] [DecidableEq σ] in
theorem norm_four_sub_le (B₁ B₂ B₃ B₄ K₁ K₂ K₃ K₄ : V) :
    ‖(B₁ - B₂ + I • B₃ - I • B₄) - (K₁ - K₂ + I • K₃ - I • K₄)‖ ≤
      ‖B₁ - K₁‖ + ‖B₂ - K₂‖ + ‖B₃ - K₃‖ + ‖B₄ - K₄‖ := by
  have e : (B₁ - B₂ + I • B₃ - I • B₄) - (K₁ - K₂ + I • K₃ - I • K₄) =
      (B₁ - K₁) - (B₂ - K₂) + I • (B₃ - K₃) - I • (B₄ - K₄) := by
    simp only [smul_sub]; abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul I (B₄ - K₄), norm_I, one_mul]
  have h1 := norm_add_le ((B₁ - K₁) - (B₂ - K₂)) (I • (B₃ - K₃))
  have h2 := norm_sub_le (B₁ - K₁) (B₂ - K₂)
  rw [norm_smul I (B₃ - K₃), norm_I, one_mul] at h1
  linarith

/-! ### Approximation in one coordinate -/

/-- **One step of Runge approximation.** Let `V` be complete. If `f` is holomorphic on the
product `∏ O k` of open sets and the closed thickening `Q.cthick ρ`, `ρ > 0`, of a cube lies in
it, then for every `ε > 0` some function holomorphic on the product in which the `j`-th factor is
replaced by `ℂ` is within `ε` of `f` on `Q`. -/
theorem exists_approx_update_univ [CompleteSpace V] {O : σ → Set ℂ} (hO : ∀ k, IsOpen (O k))
    {f : (σ → ℂ) → V} (hf : DifferentiableOn ℂ f (univ.pi O)) (Q : Cube σ) (j : σ) {ρ : ℝ}
    (hρ : 0 < ρ) (hQO : Q.cthick ρ ⊆ univ.pi O) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : (σ → ℂ) → V, DifferentiableOn ℂ g (univ.pi (Function.update O j univ)) ∧
      ∀ z ∈ Q.toSet, ‖f z - g z‖ ≤ ε := by
  set a : ℂ := Q.lo j - (ρ + ρ * I) with ha
  set b : ℂ := Q.hi j + (ρ + ρ * I) with hb
  have hare : a.re = (Q.lo j).re - ρ := by simp [ha]
  have haim : a.im = (Q.lo j).im - ρ := by simp [ha]
  have hbre : b.re = (Q.hi j).re + ρ := by simp [hb]
  have hbim : b.im = (Q.hi j).im + ρ := by simp [hb]
  have hab : a.re ≤ b.re := by rw [hare, hbre]; linarith [Q.re_le j]
  have hab' : a.im ≤ b.im := by rw [haim, hbim]; linarith [Q.im_le j]
  -- inserting points of the closed Cauchy rectangle into points of `Q` stays in `Q.cthick ρ`
  have hins : ∀ z ∈ Q.toSet, ∀ ζ ∈ [[a.re, b.re]] ×ℂ [[a.im, b.im]],
      Function.update z j ζ ∈ Q.cthick ρ := by
    intro z hz ζ hζ k
    rw [mem_reProdIm, uIcc_of_le hab, uIcc_of_le hab', hare, hbre, haim, hbim] at hζ
    by_cases hk : k = j
    · subst hk
      simp only [Function.update_self]
      exact ⟨hζ.1.1, hζ.1.2, hζ.2.1, hζ.2.2⟩
    · simp only [Function.update_of_ne hk]
      obtain ⟨h1, h2, h3, h4⟩ := hz k
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hbdO : ∀ ζ ∈ rectBoundary a b, ζ ∈ O j := by
    intro ζ hζ
    have := Set.mem_univ_pi.1 (hQO (hins Q.lo Q.lo_mem ζ (rectBoundary_subset a b hζ))) j
    rwa [Function.update_self] at this
  have hopen : IsOpen (univ.pi (Function.update O j univ)) :=
    isOpen_set_pi finite_univ fun k _ => by
      by_cases hk : k = j
      · subst hk; simp
      · rw [Function.update_of_ne hk]; exact hO k
  have hmemD : ∀ z ∈ univ.pi (Function.update O j univ), ∀ ζ ∈ rectBoundary a b,
      Function.update z j ζ ∈ univ.pi O := by
    intro z hz ζ hζ
    refine Set.mem_univ_pi.2 fun k => ?_
    by_cases hk : k = j
    · subst hk; rw [Function.update_self]; exact hbdO ζ hζ
    · rw [Function.update_of_ne hk]
      have := Set.mem_univ_pi.1 hz k
      rwa [Function.update_of_ne hk] at this
  obtain ⟨M, hM⟩ :=
    (Q.isCompact_cthick ρ).exists_bound_of_continuousOn (hf.continuousOn.mono hQO)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM Q.lo (Q.toSet_subset_cthick hρ.le Q.lo_mem))
  set L := 2 * (b.re - a.re) + 2 * (b.im - a.im) with hL
  have hlim : Tendsto (fun T : ℝ => Real.exp (-(T * ρ)) / ρ * M * L) atTop (𝓝 0) := by
    have : Tendsto (fun T : ℝ => Real.exp (-(T * ρ))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hρ)
    simpa using ((this.div_const ρ).mul_const M).mul_const L
  obtain ⟨T, hTε, hT⟩ := ((hlim.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).exists
  refine ⟨rungeApprox f j a b T, differentiableOn_rungeApprox hopen hf j T hab hab' hmemD,
    fun z hz => ?_⟩
  set F : ℂ → V := fun ζ => f (Function.update z j ζ) with hF
  have hFc : ContinuousOn F ([[a.re, b.re]] ×ℂ [[a.im, b.im]]) :=
    hf.continuousOn.comp (differentiable_update_right j z).continuous.continuousOn
      fun ζ hζ => hQO (hins z hz ζ hζ)
  have hFd : DifferentiableOn ℂ F (Ioo a.re b.re ×ℂ Ioo a.im b.im) :=
    hf.comp (differentiable_update_right j z).differentiableOn fun ζ hζ =>
      hQO (hins z hz ζ ⟨Icc_subset_uIcc (Ioo_subset_Icc_self hζ.1),
        Icc_subset_uIcc (Ioo_subset_Icc_self hζ.2)⟩)
  obtain ⟨h1, h2, h3, h4⟩ := hz j
  have hcauchy := rectIntegral_smul_inv_sub (f := F) (z := a) (w := b) (u := z j)
    (by rw [hare]; linarith) (by rw [hbre]; linarith) (by rw [haim]; linarith)
    (by rw [hbim]; linarith) hFc hFd
  have hFz : F (z j) = f z := by simp [F]
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hfz : f z = (2 * π * I)⁻¹ • rectIntegral (fun ζ => (ζ - z j)⁻¹ • F ζ) a b := by
    rw [hcauchy, smul_smul, inv_mul_cancel₀ h2pi, one_smul, hFz]
  -- the four sides
  have hbot : ∀ x ∈ Icc a.re b.re, ((x : ℂ) + a.im * I) ∈ rectBoundary a b := fun x hx =>
    Or.inl (Or.inl (Or.inl ⟨x, Icc_subset_uIcc hx, rfl⟩))
  have htop : ∀ x ∈ Icc a.re b.re, ((x : ℂ) + b.im * I) ∈ rectBoundary a b := fun x hx =>
    Or.inl (Or.inl (Or.inr ⟨x, Icc_subset_uIcc hx, rfl⟩))
  have hrt : ∀ y ∈ Icc a.im b.im, ((b.re : ℂ) + y * I) ∈ rectBoundary a b := fun y hy =>
    Or.inl (Or.inr ⟨y, Icc_subset_uIcc hy, rfl⟩)
  have hlt : ∀ y ∈ Icc a.im b.im, ((a.re : ℂ) + y * I) ∈ rectBoundary a b := fun y hy =>
    Or.inr ⟨y, Icc_subset_uIcc hy, rfl⟩
  have hcont : ∀ {γ : ℝ → ℂ} {α β : ℝ}, Continuous γ →
      (∀ θ ∈ Icc α β, γ θ ∈ rectBoundary a b) →
      ContinuousOn (fun θ => f (Function.update z j (γ θ))) (Icc α β) := fun hγ hγb =>
    hFc.comp hγ.continuousOn fun θ hθ => rectBoundary_subset a b (hγb θ hθ)
  have hbd : ∀ {γ : ℝ → ℂ} {α β : ℝ}, (∀ θ ∈ Icc α β, γ θ ∈ rectBoundary a b) →
      ∀ θ ∈ Icc α β, ‖f (Function.update z j (γ θ))‖ ≤ M := fun hγb θ hθ =>
    hM _ (hins z hz _ (rectBoundary_subset a b (hγb θ hθ)))
  have e₁ := norm_sideIntegral_sub_le (f := f) j z (γ := fun x : ℝ => (x : ℂ) + a.im * I)
    (by fun_prop) hab (u := I) (by simp) hT hρ
    (fun x _ => by simp; rw [haim]; linarith) (hcont (by fun_prop) hbot) (hbd hbot)
  have e₂ := norm_sideIntegral_sub_le (f := f) j z (γ := fun x : ℝ => (x : ℂ) + b.im * I)
    (by fun_prop) hab (u := -I) (by simp) hT hρ
    (fun x _ => by simp; rw [hbim]; linarith) (hcont (by fun_prop) htop) (hbd htop)
  have e₃ := norm_sideIntegral_sub_le (f := f) j z (γ := fun y : ℝ => (b.re : ℂ) + y * I)
    (by fun_prop) hab' (u := 1) (by simp) hT hρ
    (fun y _ => by simp; rw [hbre]; linarith) (hcont (by fun_prop) hrt) (hbd hrt)
  have e₄ := norm_sideIntegral_sub_le (f := f) j z (γ := fun y : ℝ => (a.re : ℂ) + y * I)
    (by fun_prop) hab' (u := -1) (by simp) hT hρ
    (fun y _ => by simp; rw [hare]; linarith) (hcont (by fun_prop) hlt) (hbd hlt)
  rw [hfz, rungeApprox, ← smul_sub, norm_smul]
  have hinv : ‖(2 * π * I : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    refine inv_le_one_of_one_le₀ ?_
    have : ‖(2 * π * I : ℂ)‖ = 2 * π := by
      simp [abs_of_pos Real.pi_pos]
    rw [this]; linarith [Real.two_le_pi]
  have hsum := norm_four_sub_le
    (∫ x : ℝ in a.re..b.re, ((x : ℂ) + a.im * I - z j)⁻¹ • F ((x : ℂ) + a.im * I))
    (∫ x : ℝ in a.re..b.re, ((x : ℂ) + b.im * I - z j)⁻¹ • F ((x : ℂ) + b.im * I))
    (∫ y : ℝ in a.im..b.im, ((b.re : ℂ) + y * I - z j)⁻¹ • F ((b.re : ℂ) + y * I))
    (∫ y : ℝ in a.im..b.im, ((a.re : ℂ) + y * I - z j)⁻¹ • F ((a.re : ℂ) + y * I))
    (∫ x : ℝ in a.re..b.re,
        truncKernel I T (x + a.im * I) (z j) • f (Function.update z j (x + a.im * I)))
    (∫ x : ℝ in a.re..b.re,
        truncKernel (-I) T (x + b.im * I) (z j) • f (Function.update z j (x + b.im * I)))
    (∫ y : ℝ in a.im..b.im,
        truncKernel 1 T (b.re + y * I) (z j) • f (Function.update z j (b.re + y * I)))
    (∫ y : ℝ in a.im..b.im,
        truncKernel (-1) T (a.re + y * I) (z j) • f (Function.update z j (a.re + y * I)))
  have hE : 0 ≤ Real.exp (-(T * ρ)) / ρ * M := by positivity
  calc ‖(2 * π * I : ℂ)⁻¹‖ * ‖rectIntegral (fun ζ => (ζ - z j)⁻¹ • F ζ) a b - _‖
      ≤ 1 * (Real.exp (-(T * ρ)) / ρ * M * L) := by
        refine mul_le_mul hinv ?_ (norm_nonneg _) zero_le_one
        refine hsum.trans ?_
        rw [hL]
        linarith
    _ ≤ ε := by rw [one_mul]; exact hTε.le

/-! ### Approximation on cubes -/

/-- Runge approximation on a cube from a product neighbourhood: under the hypotheses of
`exists_approx_update_univ` (`V` complete, `ρ > 0`, `Q.cthick ρ ⊆ ∏ O k`), for every `ε > 0` some
entire function is within `ε` of `f` on `Q`. -/
theorem exists_differentiable_approx_of_pi [CompleteSpace V] {O : σ → Set ℂ}
    (hO : ∀ k, IsOpen (O k)) {f : (σ → ℂ) → V} (hf : DifferentiableOn ℂ f (univ.pi O))
    (Q : Cube σ) {ρ : ℝ} (hρ : 0 < ρ) (hQO : Q.cthick ρ ⊆ univ.pi O) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : (σ → ℂ) → V, Differentiable ℂ g ∧ ∀ z ∈ Q.toSet, ‖f z - g z‖ ≤ ε := by
  suffices H : ∀ s : Finset σ, ∀ O : σ → Set ℂ, (∀ k, IsOpen (O k)) → (∀ k ∉ s, O k = univ) →
      ∀ f : (σ → ℂ) → V, DifferentiableOn ℂ f (univ.pi O) → Q.cthick ρ ⊆ univ.pi O →
      ∀ ε > 0, ∃ g : (σ → ℂ) → V, Differentiable ℂ g ∧ ∀ z ∈ Q.toSet, ‖f z - g z‖ ≤ ε from
    H Finset.univ O hO (fun k hk => absurd (Finset.mem_univ k) hk) f hf hQO ε hε
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro O _ hOs f hf _ ε hε
    have hpi : univ.pi O = univ := by
      ext z; simp [hOs _ (Finset.notMem_empty _)]
    refine ⟨f, ?_, fun z _ => by simp [hε.le]⟩
    rw [hpi] at hf
    exact differentiableOn_univ.1 hf
  | @insert j s hj ih =>
    intro O hO hOs f hf hQO ε hε
    obtain ⟨g₁, hg₁, hfg₁⟩ := exists_approx_update_univ hO hf Q j hρ hQO (half_pos hε)
    have hO' : ∀ k, IsOpen (Function.update O j univ k) := fun k => by
      by_cases hk : k = j
      · subst hk; simp
      · rw [Function.update_of_ne hk]; exact hO k
    have hOs' : ∀ k ∉ s, Function.update O j univ k = univ := fun k hk => by
      by_cases hkj : k = j
      · subst hkj; simp
      · rw [Function.update_of_ne hkj]; exact hOs k (by simp [hkj, hk])
    have hsub : univ.pi O ⊆ univ.pi (Function.update O j univ) := Set.pi_mono fun k _ => by
      by_cases hk : k = j
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    obtain ⟨g, hg, hg₁g⟩ :=
      ih (Function.update O j univ) hO' hOs' g₁ hg₁ (hQO.trans hsub) (ε / 2) (half_pos hε)
    refine ⟨g, hg, fun z hz => ?_⟩
    calc ‖f z - g z‖ = ‖(f z - g₁ z) + (g₁ z - g z)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖f z - g₁ z‖ + ‖g₁ z - g z‖ := norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (hfg₁ z hz) (hg₁g z hz)
      _ = ε := add_halves ε

/-- **Runge approximation on a cube.** A function with values in a complete complex normed
space, holomorphic on an open neighbourhood of a cube, is a uniform limit on the cube of entire
functions. -/
theorem exists_differentiable_approx [CompleteSpace V] (Q : Cube σ) {U : Set (σ → ℂ)}
    (hU : IsOpen U) (hQU : Q.toSet ⊆ U) {f : (σ → ℂ) → V} (hf : DifferentiableOn ℂ f U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : (σ → ℂ) → V, Differentiable ℂ g ∧ ∀ z ∈ Q.toSet, ‖f z - g z‖ ≤ ε := by
  obtain ⟨δ, hδ, hδU⟩ := Q.exists_thick_subset hU hQU
  rw [Q.thick_eq_pi] at hδU
  exact exists_differentiable_approx_of_pi (Q.isOpen_thickFactor δ) (hf.mono hδU) Q
    (half_pos hδ) ((Q.cthick_subset_thick (half_lt_self hδ)).trans (Q.thick_eq_pi δ).subset) hε

/-- **Runge approximation from a slice.** Let `V` be complete and `δ > 0`. A function
holomorphic on the box thickening `(Q.slice j t).thick (2δ)` of a slice is uniformly approximated
on `(Q.slice j t).cthick δ` by functions holomorphic on the box thickening `Q.thick (2δ)` of the
whole cube. -/
theorem exists_approx_slice [CompleteSpace V] (Q : Cube σ) (j : σ) (t : ℝ) {δ : ℝ}
    (hδ : 0 < δ) {f : (σ → ℂ) → V} (hf : DifferentiableOn ℂ f ((Q.slice j t).thick (2 * δ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : (σ → ℂ) → V, DifferentiableOn ℂ g (Q.thick (2 * δ)) ∧
      ∀ z ∈ (Q.slice j t).cthick δ, ‖f z - g z‖ ≤ ε := by
  set S := Q.slice j t
  set P := S.enlarge δ hδ.le
  have hPO : P.cthick (δ / 2) ⊆ univ.pi (S.thickFactor (2 * δ)) := by
    rw [Cube.cthick_enlarge, ← S.thick_eq_pi]
    exact S.cthick_subset_thick (by linarith)
  rw [S.thick_eq_pi] at hf
  obtain ⟨g, hg, hfg⟩ := exists_approx_update_univ (S.isOpen_thickFactor (2 * δ)) hf P j
    (half_pos hδ) hPO hε
  refine ⟨g, hg.mono fun z hz => Set.mem_univ_pi.2 fun k => ?_, fun z hz => hfg z ?_⟩
  · by_cases hk : k = j
    · subst hk; simp
    · rw [Function.update_of_ne hk]
      obtain ⟨h1, h2, h3, h4⟩ := hz k
      simp only [Cube.thickFactor, S, Cube.slice, Function.update_of_ne hk, mem_ofPred_eq]
      exact ⟨h1, h2, h3, h4⟩
  · rwa [Cube.toSet_enlarge]

end Langlands.Analysis.SeveralComplex.CartanCube
