import Langlands.Representation.NormalizedIntertwining.Archimedean.RealRankOneFourier
import Langlands.Representation.Archimedean.RealBlockMultiplier

/-! # The real rank-one chart with fixed parity -/

noncomputable section

open MeasureTheory

namespace Langlands.NormalizedIntertwining.Archimedean.RealRankOneMoments

set_option autoImplicit false

/-- The reciprocal Gamma factor for a homogeneous chart degree of parity `ε`. -/
def parityRegularizer (ε : ℕ) (u : ℂ) : ℂ :=
  (Complex.Gamma ((u + (ε : ℂ)) / 2))⁻¹

theorem differentiable_parityRegularizer (ε : ℕ) : Differentiable ℂ (parityRegularizer ε) :=
  Complex.differentiable_one_div_Gamma.comp ((differentiable_id.add_const _).div_const _)

theorem parityRegularizer_ne_zero {ε : ℕ} {u : ℂ} (h : 0 < u.re + (ε : ℝ)) :
    parityRegularizer ε u ≠ 0 := by
  apply inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos ?_)
  simp
  linarith

private theorem exists_differentiable_evenMoment_of_parity (m j : ℕ) (hj : 2 * j ≤ m) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ u : ℂ, 0 < u.re →
        f u = parityRegularizer (m % 2) u * moment (2 * j) (chartExponent m u) := by
  let b (u : ℂ) := (u + ((m % 2 : ℕ) : ℂ)) / 2
  let n := m / 2 - j
  have hm : (m : ℂ) = 2 * ((j : ℂ) + n) + ((m % 2 : ℕ) : ℂ) := by
    exact_mod_cast (show m = 2 * (j + n) + m % 2 by dsimp [n]; omega)
  have hb : Differentiable ℂ b := (differentiable_id.add_const _).div_const _
  have hd : Differentiable ℂ (fun u => chartExponent m u) :=
    ((differentiable_id.add_const _).add_const _).neg.div_const _
  refine ⟨fun u => (ascPochhammer ℂ n).eval (b u) *
      (Complex.Gamma ((j : ℂ) + 1 / 2) * (Complex.Gamma (-chartExponent m u))⁻¹),
    ((Polynomial.differentiable _).comp hb).mul
      ((Complex.differentiable_one_div_Gamma.comp hd.neg).const_mul _), ?_⟩
  intro u hu
  have hbpos : 0 < (b u).re := by
    simp [b]
    linarith [Nat.cast_nonneg (α := ℝ) (m % 2)]
  have hshift : -chartExponent m u - (j : ℂ) - 1 / 2 = b u + n := by
    dsimp [chartExponent, b]
    rw [hm]
    ring
  have hdpos : (chartExponent m u).re + (j : ℝ) < -1 / 2 := by
    simp [chartExponent]
    linarith [show (2 : ℝ) * (j : ℝ) ≤ m by exact_mod_cast hj]
  have hrec := Complex.Gamma_add_nat_div_Gamma_eq (n := n) (b u) fun k he => by
    have hh := congrArg Complex.re he
    simp at hh
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hΓ := moment_even_regularized_eq j hdpos
  rw [hshift] at hΓ
  have hn : Complex.Gamma (b u + (n : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])
  dsimp only
  change _ = (Complex.Gamma (b u))⁻¹ * _
  rw [← hrec, ← hΓ, div_eq_mul_inv]
  calc
    _ = (Complex.Gamma (b u + (n : ℂ)) * (Complex.Gamma (b u + (n : ℂ)))⁻¹) *
        ((Complex.Gamma (b u))⁻¹ * moment (2 * j) (chartExponent m u)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hn, one_mul]

/-- For a fixed degree bound, the reciprocal Gamma factor with the parity of that
bound suffices to continue each monomial moment. -/
theorem exists_differentiable_chartMoment_of_parity {m p : ℕ} (hp : p ≤ m) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ u : ℂ, 0 < u.re →
      f u = parityRegularizer (m % 2) u * moment p (chartExponent m u) := by
  rcases Nat.even_or_odd p with he | ho
  · obtain ⟨j, rfl⟩ := even_iff_exists_two_mul.mp he
    exact exists_differentiable_evenMoment_of_parity m j hp
  · refine ⟨fun _ => 0, differentiable_const _, fun u _ => ?_⟩
    rw [moment_odd_eq_zero ho, mul_zero]

/-- A binomial chart integral continues with the reciprocal Gamma factor of its own parity. -/
theorem exists_differentiable_binomialChartIntegral_of_parity (m : ℕ) (a : ℂ) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ u : ℂ, 0 < u.re →
      let integrand := fun y : ℝ =>
        ((y : ℂ) + a) ^ m * ((1 + y ^ 2 : ℝ) : ℂ) ^ chartExponent m u
      Integrable integrand ∧ f u = parityRegularizer (m % 2) u * ∫ y, integrand y := by
  have hm (p : Fin (m + 1)) :=
    exists_differentiable_chartMoment_of_parity (Nat.le_of_lt_succ p.isLt)
  choose f hf he using hm
  let c (p : Fin (m + 1)) : ℂ := a ^ (m - (p : ℕ)) * (m.choose p : ℂ)
  refine ⟨fun u => ∑ p, c p * f p u,
    Differentiable.fun_sum (fun p _ => (hf p).const_mul (c p)), fun u hu => ?_⟩
  have hi (p : Fin (m + 1)) : Integrable (fun y => c p * monomial p (chartExponent m u) y) :=
    (integrable_chartMonomial (Nat.le_of_lt_succ p.isLt) hu).const_mul _
  have hexpand (y : ℝ) : ((y : ℂ) + a) ^ m =
      ∑ p : Fin (m + 1), c p * (y : ℂ) ^ (p : ℕ) := by
    rw [add_pow,
      Fin.sum_univ_eq_sum_range (fun p : ℕ => a ^ (m - p) * (m.choose p : ℂ) * (y : ℂ) ^ p)]
    exact Finset.sum_congr rfl fun p _ => by ring
  dsimp only
  simp_rw [hexpand, Finset.sum_mul, mul_assoc]
  change Integrable (fun y => ∑ p, c p * monomial p (chartExponent m u) y) ∧
    _ = parityRegularizer (m % 2) u * ∫ y, ∑ p, c p * monomial p (chartExponent m u) y
  refine ⟨integrable_finsetSum _ (fun p _ => hi p), ?_⟩
  rw [integral_finsetSum _ (fun p _ => hi p), Finset.mul_sum]
  simp_rw [integral_const_mul, he _ u hu, moment,
    mul_left_comm (c _) (parityRegularizer (m % 2) u)]

end Langlands.NormalizedIntertwining.Archimedean.RealRankOneMoments

namespace Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier

open Set RealRankOneMoments Langlands.Archimedean.RealBlockFourierFinite
  Langlands.Archimedean.RealSwapLandingRankOne

set_option autoImplicit false

private theorem cotan_mode_integral_eq {m : ℕ} {a : ℂ} {k : ℤ}
    (ha : ∀ θ ∈ Ioo 0 Real.pi, ((Real.sin θ : ℂ) * ((cotan θ : ℂ) + a)) ^ m = expMode k θ)
    (u : ℂ) :
    (∫ y : ℝ, ((y : ℂ) + a) ^ m * ((1 + y ^ 2 : ℝ) : ℂ) ^ chartExponent m u) =
      ∫ θ in Ioo 0 Real.pi, modeIntegrand k u θ := by
  rw [integral_eq_integral_cotan]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  let S : ℂ := (Real.sin θ : ℂ)
  have hs := sin_pos_of_mem_Ioo hθ
  have hS : S ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hcot : 1 + cotan θ ^ 2 = (Real.sin θ ^ 2)⁻¹ := by
    rw [cotan, ← one_div, div_pow]
    apply (eq_div_iff (pow_ne_zero _ hs.ne')).2
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hbase : (((Real.sin θ ^ 2)⁻¹ : ℝ) : ℂ) = S ^ (-(2 : ℂ)) := by
    rw [Complex.cpow_neg, show S ^ (2 : ℂ) = S ^ (2 : ℕ) from Complex.cpow_natCast S 2]
    simp [S]
  have harg : (Complex.log S * (-(2 : ℂ))).im = 0 := by
    dsimp [S]
    rw [← Complex.ofReal_log hs.le]
    simp [Complex.mul_im]
  have hpow : (S ^ (-(2 : ℂ))) ^ chartExponent m u = S ^ (u + m + 1) := by
    rw [← Complex.cpow_mul _ (by rw [harg]; linarith [Real.pi_pos])
      (by rw [harg]; exact Real.pi_pos.le)]
    congr 1
    unfold chartExponent
    ring
  dsimp only
  rw [Complex.real_smul, hcot, hbase, hpow]
  change S ^ (-(2 : ℂ)) * (((cotan θ : ℂ) + a) ^ m * S ^ (u + m + 1)) =
    S ^ (u - 1) * expMode k θ
  rw [← ha θ hθ, mul_pow, ← Complex.cpow_natCast S m]
  calc
    _ = S ^ (-(2 : ℂ) + (u + m + 1)) * ((cotan θ : ℂ) + a) ^ m := by
      rw [Complex.cpow_add (-(2 : ℂ)) (u + m + 1) hS]
      ring
    _ = _ := by
      rw [← mul_assoc, ← Complex.cpow_add (u - 1) (m : ℂ) hS]
      congr 2
      ring

private theorem cotan_positive_mode (m : ℕ) (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) :
    ((Real.sin θ : ℂ) * ((cotan θ : ℂ) + Complex.I)) ^ m = expMode m θ := by
  have hs : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sin_pos_of_mem_Ioo hθ).ne'
  have he : (Real.sin θ : ℂ) * ((cotan θ : ℂ) + Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cotan, Complex.ofReal_div,
      mul_add, ← mul_div_assoc, mul_div_cancel_left₀ _ hs]
  rw [he, ← Complex.exp_nat_mul, expMode]
  push_cast
  congr 1
  ring

private theorem cotan_negative_mode (m : ℕ) (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) :
    ((Real.sin θ : ℂ) * ((cotan θ : ℂ) + -Complex.I)) ^ m = expMode (-(m : ℤ)) θ := by
  have hs : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sin_pos_of_mem_Ioo hθ).ne'
  have he : (Real.sin θ : ℂ) * ((cotan θ : ℂ) + -Complex.I) =
      Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, cotan, Complex.ofReal_div, mul_add, ← mul_div_assoc,
      mul_div_cancel_left₀ _ hs, mul_neg, neg_mul]
  rw [he, ← Complex.exp_nat_mul, expMode]
  push_cast
  congr 1
  ring

/-- A real Fourier mode needs only the reciprocal Gamma factor indexed by its parity. -/
theorem exists_differentiable_modeIntegral_of_parity (k : ℤ) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ u : ℂ, 0 < u.re →
      IntegrableOn (modeIntegrand k u) (Ioo 0 Real.pi) ∧
      f u = parityRegularizer (k.natAbs % 2) u * ∫ θ in Ioo 0 Real.pi, modeIntegrand k u θ := by
  obtain ⟨_, _, hi⟩ := exists_differentiable_modeIntegral k
  obtain ⟨a, ha⟩ : ∃ a : ℂ, ∀ θ ∈ Ioo 0 Real.pi,
      ((Real.sin θ : ℂ) * ((cotan θ : ℂ) + a)) ^ k.natAbs = expMode k θ := by
    cases k with
    | ofNat m => exact ⟨Complex.I, cotan_positive_mode m⟩
    | negSucc m =>
      refine ⟨-Complex.I, fun θ hθ => ?_⟩
      have hm : -(↑(m + 1) : ℤ) = Int.negSucc m := by omega
      simpa only [Int.natAbs_negSucc, Nat.succ_eq_add_one, hm] using
        cotan_negative_mode (m + 1) θ hθ
  obtain ⟨f, hf, he⟩ := exists_differentiable_binomialChartIntegral_of_parity k.natAbs a
  refine ⟨f, hf, fun u hu => ⟨(hi u hu).1, ?_⟩⟩
  exact (he u hu).2.trans (congrArg (parityRegularizer (k.natAbs % 2) u * ·)
    (cotan_mode_integral_eq ha u))

private theorem coeff_eq_zero_of_mismatched_parity {F : ℝ → ℂ} {ε : ℕ}
    (hε : ε < 2) (hF : ∀ θ, F (θ + Real.pi) = (-1 : ℂ) ^ ε * F θ)
    {j : ℤ} (hj : j.natAbs % 2 ≠ ε) : coeff j F = 0 := by
  have hperiod : Function.Periodic F (2 * Real.pi) := by
    intro θ
    rw [show θ + 2 * Real.pi = (θ + Real.pi) + Real.pi by ring, hF, hF,
      ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨ε, rfl⟩, one_mul]
  have hshift : (fun θ => F (θ + Real.pi)) = (-1 : ℂ) ^ ε • F := by
    funext θ
    exact hF θ
  have he := coeff_comp_add hperiod j Real.pi
  have hmode : expMode j Real.pi = (-1 : ℂ) ^ j := by
    rw [expMode, mul_assoc, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [hshift, coeff_smul, hmode] at he
  by_contra hn
  have hsign := mul_right_cancel₀ hn he
  simp only [neg_one_pow_eq_ite, neg_one_zpow_eq_ite, ← Int.natAbs_even, Nat.even_iff,
    Nat.mod_eq_of_lt hε] at hsign
  have hcases : ε = 0 ∨ ε = 1 := by omega
  rcases hcases with hzero | hone
  · have hjone : j.natAbs % 2 = 1 := by omega
    norm_num [hzero, hjone] at hsign
  · have hjzero : j.natAbs % 2 = 0 := by omega
    norm_num [hone, hjzero] at hsign

/-- A trigonometric polynomial with fixed sign under translation by `π` continues after
multiplication by the reciprocal Gamma factor for that sign. -/
theorem exists_differentiable_trigPolyIntegral_of_parity {D ε : ℕ} {F : ℝ → ℂ}
    (hF : F ∈ trigPoly D) (hε : ε < 2)
    (hsign : ∀ θ, F (θ + Real.pi) = (-1 : ℂ) ^ ε * F θ) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ u : ℂ, 0 < u.re →
      let integrand := fun θ : ℝ => (Real.sin θ : ℂ) ^ (u - 1) * F θ
      IntegrableOn integrand (Ioo 0 Real.pi) ∧
      f u = parityRegularizer ε u * ∫ θ in Ioo 0 Real.pi, integrand θ := by
  choose f hf he using exists_differentiable_modeIntegral_of_parity
  let c (j : ℤ) := (2 * (Real.pi : ℂ))⁻¹ * coeff j F
  let I := Finset.Icc (-(D : ℤ)) D
  let J := I.filter fun j => j.natAbs % 2 = ε
  refine ⟨fun u => ∑ j ∈ J, c j * f j u,
    Differentiable.fun_sum (fun j _ => (hf j).const_mul (c j)), fun u hu => ?_⟩
  have hsum : (fun θ : ℝ => (Real.sin θ : ℂ) ^ (u - 1) * F θ) =
      fun θ => ∑ j ∈ J, c j * modeIntegrand j u θ := by
    funext θ
    rw [eq_sum_coeff_of_mem_trigPoly hF θ, ← mul_assoc]
    have hfilter : ∑ j ∈ I, coeff j F * expMode j θ = ∑ j ∈ J, coeff j F * expMode j θ := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro j hj hj'
      have hne : j.natAbs % 2 ≠ ε := fun hh => hj' (Finset.mem_filter.mpr ⟨hj, hh⟩)
      simp [coeff_eq_zero_of_mismatched_parity hε hsign hne]
    rw [hfilter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold c modeIntegrand; ring
  have hi (j : ℤ) : IntegrableOn (fun θ => c j * modeIntegrand j u θ) (Ioo 0 Real.pi) :=
    (he j u hu).1.const_mul _
  dsimp only
  rw [hsum]
  refine ⟨integrable_finsetSum _ (fun j _ => hi j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j), Finset.mul_sum]
  simp_rw [integral_const_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [(he j u hu).2, (Finset.mem_filter.mp hj).2]
  ring

/-- The Fourier integral of the real rank-one angle kernel. -/
def modeIntegral (k : ℤ) (u : ℂ) : ℂ :=
  ∫ θ in Ioo 0 Real.pi, modeIntegrand k u θ

private theorem integrableOn_mode {u : ℂ} (hu : 0 < u.re) (k : ℤ) :
    IntegrableOn (modeIntegrand k u) (Ioo 0 Real.pi) := by
  obtain ⟨_, _, h⟩ := exists_differentiable_modeIntegral k
  exact (h u hu).1

private theorem hasDerivAt_expMode (k : ℤ) (θ : ℝ) :
    HasDerivAt (expMode k) (expMode k θ * ((k : ℂ) * Complex.I)) θ := by
  unfold expMode
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
    ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (k : ℂ) |>.mul_const Complex.I).cexp

private theorem modeAntiderivative_deriv (j : ℤ) {u : ℂ} (hu : u ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun x : ℝ => (Real.sin x : ℂ) ^ u * expMode (j + 1) x)
      ((u + (j : ℂ) + 1) / 2 * modeIntegrand (j + 2) u θ +
        (u - (j : ℂ) - 1) / 2 * modeIntegrand j u θ) θ := by
  have hs := sin_pos_of_mem_Ioo hθ
  have hsin := (hasDerivAt_ofReal_cpow_const hs.ne' hu).scomp θ (Real.hasDerivAt_sin θ)
  have h := hsin.mul (hasDerivAt_expMode (j + 1) θ)
  convert h using 1 <;> try rfl
  have hpos : expMode 1 θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    simp only [expMode, Int.cast_one, one_mul, Complex.exp_mul_I, Complex.ofReal_cos,
      Complex.ofReal_sin]
  have hneg : expMode (-1) θ = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [expMode, Int.cast_neg, Int.cast_one, neg_one_mul, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin, neg_mul, sub_eq_add_neg]
  have hp := congrFun (expMode_add (j + 1) 1) θ
  have hn := congrFun (expMode_add (j + 1) (-1)) θ
  simp only [Pi.mul_apply, add_assoc, show (1 : ℤ) + 1 = 2 from rfl, add_neg_cancel,
    add_zero] at hp hn
  have hpow : (Real.sin θ : ℂ) ^ u = (Real.sin θ : ℂ) ^ (u - 1) * (Real.sin θ : ℂ) := by
    calc
      (Real.sin θ : ℂ) ^ u = (Real.sin θ : ℂ) ^ (u - 1 + 1) := by rw [sub_add_cancel]
      _ = _ := by
        rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hs.ne'), Complex.cpow_one]
  simp only [modeIntegrand, ← hp, ← hn, hpos, hneg, Int.cast_add, Int.cast_one, Complex.real_smul,
    Function.comp_apply]
  rw [hpow]
  ring

/-- In the right half-plane, the mode integrals obey the rank-one Fourier recurrence. -/
theorem modeIntegral_recurrence {u : ℂ} (hu : 0 < u.re) (j : ℤ) :
    modeIntegral (j + 2) u * (u + 1 + (j : ℂ)) =
      ((j : ℂ) + 1 - u) * modeIntegral j u := by
  let F (θ : ℝ) := (Real.sin θ : ℂ) ^ u * expMode (j + 1) θ
  let f (θ : ℝ) := (u + (j : ℂ) + 1) / 2 * modeIntegrand (j + 2) u θ +
    (u - (j : ℂ) - 1) / 2 * modeIntegrand j u θ
  have hπ := Real.pi_pos.le
  have hF : Continuous F :=
    ((Complex.continuous_ofReal_cpow_const hu).comp Real.continuous_sin).mul (continuous_expMode _)
  have hu₀ : u ≠ 0 := ne_of_apply_ne Complex.re hu.ne'
  have hderiv : ∀ θ ∈ Ioo 0 Real.pi, HasDerivAt F (f θ) θ :=
    fun _ hθ => modeAntiderivative_deriv j hu₀ hθ
  have h₁ := (integrableOn_mode hu (j + 2)).const_mul ((u + (j : ℂ) + 1) / 2)
  have h₂ := (integrableOn_mode hu j).const_mul ((u - (j : ℂ) - 1) / 2)
  have hfi : IntervalIntegrable f volume 0 Real.pi :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hπ).mpr (h₁.add h₂)
  have hz := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hπ hF.continuousOn hderiv hfi
  rw [intervalIntegral.integral_of_le hπ, integral_Ioc_eq_integral_Ioo] at hz
  unfold f at hz
  rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul] at hz
  simp only [F, Real.sin_zero, Real.sin_pi, Complex.ofReal_zero, Complex.zero_cpow hu₀, zero_mul,
    sub_zero] at hz
  unfold modeIntegral
  linear_combination 2 * hz

private theorem modeIntegral_zero_eq_moment (u : ℂ) :
    modeIntegral 0 u = moment 0 (chartExponent 0 u) := by
  simpa only [modeIntegral, moment, monomial, pow_zero, one_mul, Nat.cast_zero] using
    (cotan_mode_integral_eq (cotan_positive_mode 0) u).symm

private theorem modeIntegral_one_eq_zero_succ {u : ℂ} (hu : 0 < u.re) :
    modeIntegral 1 u = Complex.I * modeIntegral 0 (u + 1) := by
  let d := chartExponent 1 u
  have h₁ : Integrable (monomial 1 d) := integrable_chartMonomial (by decide) hu
  have h₀ : Integrable (monomial 0 d) := integrable_chartMonomial (by decide) hu
  have he (y : ℝ) :
      ((y : ℂ) + Complex.I) ^ (1 : ℕ) * ((1 + y ^ 2 : ℝ) : ℂ) ^ chartExponent 1 u =
        monomial 1 d y + Complex.I * monomial 0 d y := by
    simp [monomial, d, add_mul]
  have hd : d = chartExponent 0 (u + 1) := by
    unfold d chartExponent
    push_cast
    ring
  have hc : (∫ y : ℝ, ((y : ℂ) + Complex.I) ^ (1 : ℕ) *
      ((1 + y ^ 2 : ℝ) : ℂ) ^ chartExponent 1 u) = modeIntegral 1 u :=
    cotan_mode_integral_eq (cotan_positive_mode 1) u
  rw [← hc, modeIntegral_zero_eq_moment, ← hd]
  simp_rw [he]
  rw [integral_add h₁ (h₀.const_mul Complex.I), integral_const_mul, ← moment, ← moment,
    moment_odd_eq_zero (by decide : Odd (1 : ℕ)), zero_add]

/-- In the right half-plane, the zeroth mode is the real Gamma quotient. -/
theorem modeIntegral_zero_eq_gammaReal {u : ℂ} (hu : 0 < u.re) :
    modeIntegral 0 u = Complex.Gammaℝ u / Complex.Gammaℝ (u + 1) := by
  let d := chartExponent 0 u
  have hd : d.re + ((0 : ℕ) : ℝ) < -1 / 2 := by
    simp only [d, chartExponent, Nat.cast_zero, add_zero, Complex.div_ofNat_re,
      Complex.neg_re, Complex.add_re, Complex.one_re]
    linarith
  have hΓ := moment_even_mul_Gamma 0 hd
  have hd₁ : -d = (u + 1) / 2 := by
    simp [d, chartExponent, ← neg_div]
  have hd₀ : -d - ((0 : ℕ) : ℂ) - 1 / 2 = u / 2 := by
    rw [hd₁]
    push_cast
    ring
  rw [Nat.mul_zero, hd₀, hd₁, Nat.cast_zero, zero_add, Complex.Gamma_one_half_eq] at hΓ
  have hΓne : Complex.Gamma ((u + 1) / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]
    linarith
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpow : (Real.pi : ℂ) ^ (-u / 2) * (Real.pi : ℂ) ^ ((u + 1) / 2) =
      (Real.pi : ℂ) ^ ((1 : ℂ) / 2) := by
    rw [← Complex.cpow_add _ _ hπ, show -u / 2 + (u + 1) / 2 = (1 : ℂ) / 2 by ring]
  rw [modeIntegral_zero_eq_moment]
  calc
    _ = (Real.pi : ℂ) ^ ((1 : ℂ) / 2) * Complex.Gamma (u / 2) / Complex.Gamma ((u + 1) / 2) :=
      (eq_div_iff hΓne).mpr hΓ
    _ = _ := by
      simp only [Complex.Gammaℝ_def, div_eq_mul_inv, mul_inv, ← Complex.cpow_neg]
      rw [show -(-(u + 1) * (2 : ℂ)⁻¹) = (u + 1) / 2 by ring]
      simp only [div_eq_mul_inv] at hpow ⊢
      rw [← hpow]
      ring

private theorem modeIntegral_neg_nat (m : ℕ) (u : ℂ) :
    modeIntegral (-(m : ℤ)) u = (-1 : ℂ) ^ m * modeIntegral (m : ℤ) u := by
  let F (a : ℂ) (y : ℝ) := ((y : ℂ) + a) ^ m * ((1 + y ^ 2 : ℝ) : ℂ) ^ chartExponent m u
  have hp : (∫ y : ℝ, F Complex.I y) = modeIntegral (m : ℤ) u :=
    cotan_mode_integral_eq (cotan_positive_mode m) u
  have hn : (∫ y : ℝ, F (-Complex.I) y) = modeIntegral (-(m : ℤ)) u :=
    cotan_mode_integral_eq (cotan_negative_mode m) u
  have h (y : ℝ) : F (-Complex.I) (-y) = (-1 : ℂ) ^ m * F Complex.I y := by
    unfold F
    rw [Complex.ofReal_neg, neg_sq, ← neg_add, neg_pow, mul_assoc]
  have href := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    measurableEmbedding_neg (F (-Complex.I))
  change (∫ y : ℝ, F (-Complex.I) (-y)) = (∫ y : ℝ, F (-Complex.I) y) at href
  simp_rw [h, integral_const_mul, hp, hn] at href
  exact href.symm

open Langlands.Archimedean.RealBlockMultiplier

private theorem modeIntegral_add_twice_eq_genericSeq {u : ℂ} (hu : 0 < u.re) (ε m : ℕ) :
    modeIntegral ((ε : ℤ) + 2 * (m : ℤ)) u =
      modeIntegral (ε : ℤ) u * genericSeq u (ε : ℤ) m := by
  induction m with
  | zero => simp [genericSeq]
  | succ m ih =>
    have h := modeIntegral_recurrence hu ((ε : ℤ) + 2 * (m : ℤ))
    rw [ih] at h
    have hr := genericSeq_succ hu (show 0 ≤ (ε : ℤ) by exact_mod_cast Nat.zero_le ε) m
    have he : (ε : ℤ) + 2 * ((m + 1 : ℕ) : ℤ) = (ε : ℤ) + 2 * (m : ℤ) + 2 := by omega
    rw [he]
    have hn : u + 1 + (ε : ℂ) + 2 * (m : ℂ) ≠ 0 := by
      convert genericSeq_denom_ne_zero hu (show 0 ≤ (ε : ℤ) by exact_mod_cast Nat.zero_le ε) m using 1
      push_cast
      ring
    apply mul_right_cancel₀ hn
    push_cast at h hr ⊢
    linear_combination h - modeIntegral (ε : ℤ) u * hr

private theorem modeIntegral_eq_mul_genericMultiplier {u : ℂ} (hu : 0 < u.re)
    {ε : ℕ} (hε : ε < 2) {k : ℤ} (hk : Even (k - ε)) :
    modeIntegral k u = modeIntegral (ε : ℤ) u * genericMultiplier u (ε : ℤ) k := by
  have hpar : k.natAbs % 2 = ε := by
    rw [Int.even_iff] at hk
    omega
  have hindex : (ε : ℤ) + 2 * ((k.natAbs / 2 : ℕ) : ℤ) = (k.natAbs : ℤ) := by omega
  have hpos := modeIntegral_add_twice_eq_genericSeq hu ε (k.natAbs / 2)
  rw [hindex] at hpos
  rcases le_or_gt 0 k with hk₀ | hk₀
  · have hnat : (k.natAbs : ℤ) = k := by omega
    rw [hnat] at hpos
    rw [genericMultiplier, extend_of_nonneg hk₀]
    exact hpos
  · have hnat : -(k.natAbs : ℤ) = k := by omega
    have hI : modeIntegral k u = (-1 : ℂ) ^ k.natAbs * modeIntegral (k.natAbs : ℤ) u := by
      conv_lhs => rw [← hnat]
      exact modeIntegral_neg_nat k.natAbs u
    rw [hI, neg_one_pow_eq_pow_mod_two, hpar, hpos, genericMultiplier, extend_of_neg hk₀]
    simp only [Int.natAbs_natCast]
    ring

/-- In the right half-plane, the real rank-one Fourier integral is the generic multiplier
times the Gamma quotient of the lowest mode of its parity. -/
theorem modeIntegral_eq_gammaReal_mul_genericMultiplier {u : ℂ} (hu : 0 < u.re)
    {ε : ℕ} (hε : ε < 2) {k : ℤ} (hk : Even (k - ε)) :
    modeIntegral k u = (Complex.I ^ ε *
      (Complex.Gammaℝ (u + (ε : ℂ)) / Complex.Gammaℝ (u + (ε : ℂ) + 1))) *
      genericMultiplier u (ε : ℤ) k := by
  rw [modeIntegral_eq_mul_genericMultiplier hu hε hk]
  congr 1
  interval_cases ε
  · simpa only [Nat.cast_zero, add_zero, pow_zero, one_mul] using modeIntegral_zero_eq_gammaReal hu
  · have hu₁ : 0 < (u + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
    simp only [pow_one, Nat.cast_one]
    rw [modeIntegral_one_eq_zero_succ hu, modeIntegral_zero_eq_gammaReal hu₁]

/-- The finite Fourier multiplier obtained after removing the lowest-mode Gamma quotient. -/
def rotationFourierMultiplier (ε D : ℕ) (F : ℝ → ℂ) (u : ℂ) (φ : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ * ∑ k ∈ Finset.Icc (-(D : ℤ)) D,
    coeff k F * genericMultiplier u (ε : ℤ) k * expMode k φ

/-- The angle integral of a translated trigonometric polynomial of fixed parity is its
finite Fourier multiplier times the common lowest-mode Gamma quotient. -/
theorem angleIntegral_translate_eq_fourierMultiplier {D ε : ℕ} {F : ℝ → ℂ}
    (hF : F ∈ trigPoly D) (hε : ε < 2)
    (hsign : ∀ θ, F (θ + Real.pi) = (-1 : ℂ) ^ ε * F θ)
    {u : ℂ} (hu : 0 < u.re) (φ : ℝ) :
    IntegrableOn (fun θ : ℝ => (Real.sin θ : ℂ) ^ (u - 1) * F (θ + φ)) (Ioo 0 Real.pi) ∧
      (∫ θ in Ioo 0 Real.pi, (Real.sin θ : ℂ) ^ (u - 1) * F (θ + φ)) =
        (Complex.I ^ ε * (Complex.Gammaℝ (u + (ε : ℂ)) / Complex.Gammaℝ (u + (ε : ℂ) + 1))) *
          rotationFourierMultiplier ε D F u φ := by
  let J := Finset.Icc (-(D : ℤ)) D
  let a (k : ℤ) := coeff k F * expMode k φ
  have hsum : (fun θ : ℝ => (Real.sin θ : ℂ) ^ (u - 1) * F (θ + φ)) =
      fun θ => (2 * (Real.pi : ℂ))⁻¹ * ∑ k ∈ J, a k * modeIntegrand k u θ := by
    funext θ
    rw [eq_sum_coeff_of_mem_trigPoly hF, mul_left_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have hmode : expMode k (θ + φ) = expMode k θ * expMode k φ := by
      unfold expMode
      rw [Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]
    rw [hmode]
    unfold a modeIntegrand
    ring
  have hint (k : ℤ) : IntegrableOn (fun θ => a k * modeIntegrand k u θ) (Ioo 0 Real.pi) :=
    (integrableOn_mode hu k).const_mul _
  rw [hsum]
  refine ⟨(integrable_finsetSum _ (fun k _ => hint k)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun k _ => hint k)]
  simp_rw [integral_const_mul]
  unfold rotationFourierMultiplier
  conv_rhs => rw [mul_left_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k.natAbs % 2 = ε
  · have heven : Even (k - ε) := by rw [Int.even_iff]; omega
    change a k * modeIntegral k u = _
    rw [modeIntegral_eq_gammaReal_mul_genericMultiplier hu hε heven]
    unfold a
    ring
  · simp [a, coeff_eq_zero_of_mismatched_parity hε hsign hk]

/-- Each translated evaluation of the finite multiplier is analytic in the half-plane
`Re u > -1`, since the denominators of the mode multipliers have positive real part there. -/
theorem analyticAt_rotationFourierMultiplier (ε D : ℕ) (F : ℝ → ℂ) (φ : ℝ)
    {u : ℂ} (hu : -1 < u.re) :
    AnalyticAt ℂ (fun z => rotationFourierMultiplier ε D F z φ) u := by
  unfold rotationFourierMultiplier
  refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun k _ => ?_)
  refine (analyticAt_const.mul ?_).mul analyticAt_const
  have h (m : ℕ) : AnalyticAt ℂ (fun z => genericSeq z (ε : ℤ) m) u := by
    unfold genericSeq
    refine Finset.analyticAt_fun_prod _ fun l _ => ?_
    refine (analyticAt_const.sub analyticAt_id).div
      (analyticAt_const.add analyticAt_id) ?_
    intro hz
    have hr := congrArg Complex.re hz
    norm_num [Complex.add_re, Complex.mul_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) ε, Nat.cast_nonneg (α := ℝ) l]
  unfold genericMultiplier Langlands.Archimedean.RealBlockMultiplier.extend
  split_ifs with hk
  · exact h _
  · exact analyticAt_const.mul (h _)

private theorem coeff_sum_modes (l : ℤ) (J : Finset ℤ) (a : ℤ → ℂ) :
    coeff l (∑ k ∈ J, a k • expMode k) = ∑ k ∈ J, a k * coeff l (expMode k) := by
  induction J using Finset.induction_on with
  | empty => simp [coeff_zero_fun]
  | insert k J hk ih =>
    have hcts : Continuous (∑ j ∈ J, a j • expMode j) := by
      have hfun : (∑ j ∈ J, a j • expMode j) = fun θ => ∑ j ∈ J, (a j • expMode j) θ := by
        funext θ
        rw [Finset.sum_apply]
      rw [hfun]
      exact continuous_finsetSum J fun j _ => (continuous_expMode j).const_smul (a j)
    rw [Finset.sum_insert hk, Finset.sum_insert hk,
      coeff_add ((continuous_expMode k).const_smul _) hcts l, coeff_smul, ih]

/-- If the finite multiplier vanishes at all angles and its mode factors are nonzero,
the original trigonometric polynomial vanishes at all angles. -/
theorem eq_zero_of_rotationFourierMultiplier_eq_zero {D ε : ℕ} {F : ℝ → ℂ}
    (hF : F ∈ trigPoly D) {u : ℂ} (hne : ∀ k, genericMultiplier u (ε : ℤ) k ≠ 0)
    (h : (fun φ => rotationFourierMultiplier ε D F u φ) = 0) : F = 0 := by
  let J := Finset.Icc (-(D : ℤ)) D
  let a (k : ℤ) := coeff k F * genericMultiplier u (ε : ℤ) k
  let c := (2 * (Real.pi : ℂ))⁻¹
  have hπ : 2 * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hmul : (fun φ => rotationFourierMultiplier ε D F u φ) =
      c • (∑ k ∈ J, a k • expMode k) := by
    funext φ
    simp only [rotationFourierMultiplier, c, J, a, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [hmul] at h
  have hcoeff (k : ℤ) (hk : k ∈ J) : coeff k F = 0 := by
    have hzero := congrArg (coeff k) h
    rw [coeff_zero_fun, coeff_smul, coeff_sum_modes] at hzero
    simp only [coeff_expMode, mul_ite, mul_zero, Finset.sum_ite_eq', hk, ite_true] at hzero
    have ha := (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (inv_ne_zero hπ))).resolve_right hπ
    exact (mul_eq_zero.mp (show coeff k F * genericMultiplier u (ε : ℤ) k = 0 from ha)).resolve_right
      (hne k)
  funext θ
  rw [eq_sum_coeff_of_mem_trigPoly hF]
  change c * (∑ k ∈ J, coeff k F * expMode k θ) = 0
  rw [Finset.sum_eq_zero (fun k hk => by rw [hcoeff k hk, zero_mul]), mul_zero]

end Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
