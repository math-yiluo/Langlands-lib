import Langlands.Representation.NormalizedIntertwining.Archimedean.RealRankOneFourier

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

end Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
