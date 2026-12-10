import Mathlib.MeasureTheory.Function.L2Space

/-! # Rescaling the measure of an `L²` space

For `ν = c • μ` with `c ≠ ∞`, a function square integrable for `μ` is square integrable for `ν`;
the identity on functions is a continuous linear map `L²(μ) → L²(ν)` multiplying inner products
by `c`. Composed with a continuous linear map `J` of the values multiplying inner products by
`s`, it multiplies inner products by `c s`. A convex combination `∑ q_i u_i` of vectors of an
inner product space with `‖∑ q_i u_i‖² = ∑ q_i ‖u_i‖²` and all `q_i > 0` has `u_i = ∑ q_j u_j`
for every `i`; in `L²` this says that `f = ∑ q_j θ_j` with
`∫ conj f · f = ∑ q_j ∫ conj θ_j · θ_j` forces `f = θ_i` almost everywhere. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace Langlands.Global

section Rescale

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {c : ℝ≥0∞}

omit [InnerProductSpace ℂ E] in
/-- An element of `L²(μ)` is square integrable for `ν = c • μ`, `c ≠ ∞`. -/
theorem memLp_of_eq_smul (hc : c ≠ ∞) (hν : ν = c • μ) (f : Lp E 2 μ) : MemLp f 2 ν := by
  rw [hν]
  exact (Lp.memLp f).smul_measure hc

/-- The null sets of `μ` are null for `ν = c • μ`. -/
theorem ae_le_of_eq_smul (hν : ν = c • μ) : ae ν ≤ ae μ := by
  rw [hν]
  exact Measure.ae_smul_measure_le c

/-- The identity on functions multiplies `L²` inner products by `c` for `ν = c • μ`. -/
theorem inner_toLp_of_eq_smul (hc : c ≠ ∞) (hν : ν = c • μ) (f g : Lp E 2 μ) :
    ⟪(memLp_of_eq_smul hc hν f).toLp f, (memLp_of_eq_smul hc hν g).toLp g⟫_ℂ =
      (c.toReal : ℂ) * ⟪f, g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  have h1 : ∫ a, ⟪((memLp_of_eq_smul hc hν f).toLp f) a,
      ((memLp_of_eq_smul hc hν g).toLp g) a⟫_ℂ ∂ν = ∫ a, ⟪f a, g a⟫_ℂ ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_of_eq_smul hc hν f),
      MemLp.coeFn_toLp (memLp_of_eq_smul hc hν g)] with a ha hb
    rw [ha, hb]
  rw [h1, hν, integral_smul_measure, Complex.real_smul]

/-- The identity on functions as a continuous linear map `L²(μ) → L²(ν)` for `ν = c • μ`,
`c ≠ ∞`. -/
def lpRescale (hc : c ≠ ∞) (hν : ν = c • μ) : Lp E 2 μ →L[ℂ] Lp E 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_of_eq_smul hc hν f).toLp f
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_of_eq_smul hc hν (f + g)),
          ae_le_of_eq_smul hν (Lp.coeFn_add f g),
          Lp.coeFn_add ((memLp_of_eq_smul hc hν f).toLp f) ((memLp_of_eq_smul hc hν g).toLp g),
          MemLp.coeFn_toLp (memLp_of_eq_smul hc hν f),
          MemLp.coeFn_toLp (memLp_of_eq_smul hc hν g)] with a h1 h2 h3 h4 h5
        rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5]
      map_smul' := fun z f => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_of_eq_smul hc hν (z • f)),
          ae_le_of_eq_smul hν (Lp.coeFn_smul z f),
          Lp.coeFn_smul z ((memLp_of_eq_smul hc hν f).toLp f),
          MemLp.coeFn_toLp (memLp_of_eq_smul hc hν f)] with a h1 h2 h3 h4
        rw [h1, h2, RingHom.id_apply, h3, Pi.smul_apply, Pi.smul_apply, h4] }
    (Real.sqrt c.toReal) fun f => by
      refine le_of_eq ?_
      have h := inner_toLp_of_eq_smul hc hν f f
      have h' : ‖(memLp_of_eq_smul hc hν f).toLp f‖ ^ 2 = (Real.sqrt c.toReal * ‖f‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, ← inner_self_eq_norm_sq (𝕜 := ℂ),
          ← inner_self_eq_norm_sq (𝕜 := ℂ) f, h]
        exact Complex.re_ofReal_mul _ _
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h'

theorem lpRescale_apply (hc : c ≠ ∞) (hν : ν = c • μ) (f : Lp E 2 μ) :
    lpRescale hc hν f = (memLp_of_eq_smul hc hν f).toLp f := rfl

/-- `lpRescale` is the identity on functions. -/
theorem coeFn_lpRescale (hc : c ≠ ∞) (hν : ν = c • μ) (f : Lp E 2 μ) :
    ⇑(lpRescale hc hν f) =ᵐ[ν] ⇑f :=
  MemLp.coeFn_toLp (memLp_of_eq_smul hc hν f)

theorem inner_lpRescale (hc : c ≠ ∞) (hν : ν = c • μ) (f g : Lp E 2 μ) :
    ⟪lpRescale hc hν f, lpRescale hc hν g⟫_ℂ = (c.toReal : ℂ) * ⟪f, g⟫_ℂ :=
  inner_toLp_of_eq_smul hc hν f g

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℂ E']

/-- Values transported by a continuous linear map `J` and the measure rescaled: the map
`L²(μ; E) → L²(ν; E')`, `f ↦ J ∘ f`, for `ν = c • μ`. -/
def lpTransport (J : E →L[ℂ] E') (hc : c ≠ ∞) (hν : ν = c • μ) : Lp E 2 μ →L[ℂ] Lp E' 2 ν :=
  (lpRescale hc hν).comp (J.compLpL 2 μ)

theorem coeFn_lpTransport (J : E →L[ℂ] E') (hc : c ≠ ∞) (hν : ν = c • μ) (f : Lp E 2 μ) :
    ⇑(lpTransport J hc hν f) =ᵐ[ν] fun a => J (f a) :=
  (coeFn_lpRescale hc hν _).trans (ae_le_of_eq_smul hν (J.coeFn_compLpL f))

theorem inner_lpTransport (J : E →L[ℂ] E') {s : ℝ} (hJ : ∀ x y, ⟪J x, J y⟫_ℂ = (s : ℂ) * ⟪x, y⟫_ℂ)
    (hc : c ≠ ∞) (hν : ν = c • μ) (f g : Lp E 2 μ) :
    ⟪lpTransport J hc hν f, lpTransport J hc hν g⟫_ℂ = ((c.toReal * s : ℝ) : ℂ) * ⟪f, g⟫_ℂ := by
  change ⟪lpRescale hc hν (J.compLpL 2 μ f), lpRescale hc hν (J.compLpL 2 μ g)⟫_ℂ = _
  rw [inner_lpRescale, L2.inner_def, L2.inner_def]
  have h1 : ∫ a, ⟪(J.compLpL 2 μ f) a, (J.compLpL 2 μ g) a⟫_ℂ ∂μ =
      ∫ a, (s : ℂ) * ⟪f a, g a⟫_ℂ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [J.coeFn_compLpL f, J.coeFn_compLpL g] with a ha hb
    rw [ha, hb, hJ]
  rw [h1, integral_const_mul, Complex.ofReal_mul, mul_assoc]

omit [InnerProductSpace ℂ E] in
/-- The function of a finite sum in `L²` is almost everywhere the sum of the functions. -/
theorem lp_coeFn_finset_sum {ι' : Type*} (s : Finset ι') (u : ι' → Lp E 2 μ) :
    ⇑(∑ i ∈ s, u i) =ᵐ[μ] fun x => ∑ i ∈ s, u i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero E 2 μ
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (u a) (∑ i ∈ s, u i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2]

/-- The `L²` inner product of two square integrable complex functions is
`∫ conj f · g`. -/
theorem inner_toLp_eq_integral {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ a, (starRingEnd ℂ) (f a) * g a ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with a h1 h2
  rw [h1, h2, RCLike.inner_apply']

end Rescale

section Variance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- If `q_i > 0`, `∑ q_i = 1` and `‖∑ q_i u_i‖² = ∑ q_i ‖u_i‖²`, then every `u_i` equals the mean
`∑ q_j u_j`: the weighted variance `∑ q_i ‖u_i - ū‖² = ∑ q_i ‖u_i‖² - ‖ū‖²` vanishes. -/
theorem eq_sum_of_norm_sq_sum_eq {ι : Type*} [Fintype ι] (q : ι → ℝ) (hq : ∀ i, 0 < q i)
    (hsum : ∑ i, q i = 1) (u : ι → E)
    (h : ‖∑ i, ((q i : ℝ) : ℂ) • u i‖ ^ 2 = ∑ i, q i * ‖u i‖ ^ 2) (i : ι) :
    u i = ∑ j, ((q j : ℝ) : ℂ) • u j := by
  classical
  set ub := ∑ j, ((q j : ℝ) : ℂ) • u j with hub
  have hre : ∑ j, q j * RCLike.re ⟪u j, ub⟫_ℂ = ‖ub‖ ^ 2 := by
    have h1 : ⟪ub, ub⟫_ℂ = ∑ j, (q j : ℂ) * ⟪u j, ub⟫_ℂ := by
      conv_lhs => rw [hub]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_left, Complex.conj_ofReal]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h1, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (Complex.re_ofReal_mul _ _).symm
  have hvar : ∑ j, q j * ‖u j - ub‖ ^ 2 = 0 := by
    have hexp : ∀ j, q j * ‖u j - ub‖ ^ 2 =
        q j * ‖u j‖ ^ 2 - 2 * (q j * RCLike.re ⟪u j, ub⟫_ℂ) + q j * ‖ub‖ ^ 2 := by
      intro j
      rw [@norm_sub_sq ℂ]
      ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hsum, hre, ← h]
    ring
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ q j * ‖u j - ub‖ ^ 2 :=
    fun j _ => mul_nonneg (hq j).le (sq_nonneg _)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hvar i (Finset.mem_univ i)
  have hi' : ‖u i - ub‖ ^ 2 = 0 := (mul_eq_zero.1 hi).resolve_left (hq i).ne'
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hi'))

/-- If `f = ∑ q_j θ_j` with all `q_j > 0`, `∑ q_j = 1` and
`∫ conj f · f = ∑ q_j ∫ conj θ_j · θ_j`, all functions being square integrable, then `f = θ_i`
almost everywhere for every `i`. -/
theorem ae_eq_of_integral_mul_conj_sum_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι' : Type*} [Fintype ι'] (q : ι' → ℝ)
    (hq : ∀ i, 0 < q i) (hsum : ∑ i, q i = 1) {f : α → ℂ} (θ : ι' → α → ℂ) (hf : MemLp f 2 μ)
    (hθ : ∀ i, MemLp (θ i) 2 μ) (hfθ : ∀ x, f x = ∑ i, (q i : ℂ) * θ i x)
    (h : ∫ a, (starRingEnd ℂ) (f a) * f a ∂μ =
      ∑ i, (q i : ℂ) * ∫ a, (starRingEnd ℂ) (θ i a) * θ i a ∂μ) (i : ι') :
    f =ᵐ[μ] θ i := by
  classical
  have hU : hf.toLp f = ∑ j, (q j : ℂ) • (hθ j).toLp (θ j) := by
    refine Lp.ext ?_
    have hj : ∀ j, ⇑((q j : ℂ) • (hθ j).toLp (θ j)) =ᵐ[μ] fun x => (q j : ℂ) * θ j x :=
      fun j => (Lp.coeFn_smul _ _).trans ((hθ j).coeFn_toLp.mono fun x hx => by
        rw [Pi.smul_apply, hx, smul_eq_mul])
    filter_upwards [hf.coeFn_toLp, lp_coeFn_finset_sum Finset.univ
      (fun j => (q j : ℂ) • (hθ j).toLp (θ j)), Filter.eventually_all.2 hj] with x h1 h2 h3
    rw [h1, h2, hfθ x]
    exact Finset.sum_congr rfl fun j _ => (h3 j).symm
  have hnormsq : ∀ (g : α → ℂ) (hg : MemLp g 2 μ),
      ‖hg.toLp g‖ ^ 2 = RCLike.re (∫ a, (starRingEnd ℂ) (g a) * g a ∂μ) := fun g hg =>
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm.trans
      (congrArg RCLike.re (inner_toLp_eq_integral hg hg))
  have hvar : ‖∑ j, ((q j : ℝ) : ℂ) • (hθ j).toLp (θ j)‖ ^ 2 =
      ∑ j, q j * ‖(hθ j).toLp (θ j)‖ ^ 2 := by
    rw [← hU, hnormsq f hf, h, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hnormsq _ (hθ j)]
    exact Complex.re_ofReal_mul _ _
  have hUi := (eq_sum_of_norm_sq_sum_eq q hq hsum (fun j => (hθ j).toLp (θ j)) hvar i).trans
    hU.symm
  filter_upwards [hf.coeFn_toLp, (hθ i).coeFn_toLp] with x h1 h2
  rw [← h1, ← h2, hUi]

end Variance

end Langlands.Global
