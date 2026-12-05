import Langlands.Analysis.SeveralComplex.ProjectiveRatioDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Counting sections of a line bundle that vanish along holomorphic parametrizations

Finitely many closed balls `closedBall (z c) (R c)` in `ℂᵗ` carry analytic functions
`g c i`, `i : Fin r`, which play the role of the components of `r` sections of a line bundle
written in local trivializations. Every point of every ball is related to a point of some
half ball by a transition factor `μ` of norm at most `B`, which multiplies all `r` functions
at once. A homogeneous form of degree `k` in `r` variables then vanishes on all the balls as
soon as it lies in the kernel of an explicit linear map to `ℂ ^ (C × (Fin t → Fin (m + 1)))`,
where `B ^ k ≤ 2 ^ m` (a Schwarz-lemma argument in the style of Siegel). Counting dimensions
gives a nonzero polynomial relation among the `r - 1` ratios `g c (i + 1) / g c 0` when
`r = t + 2`. -/

noncomputable section

open Filter Function Metric Topology MvPolynomial

set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex.LineBundleSectionCounting

variable {C : Type*} [Fintype C] {t r : ℕ}

/-- **Upper bound.** Let `g c i` be analytic on the closed balls `closedBall (z c) (R c)`, and
suppose that every point `w` of every ball is related to a point `w'` of some half ball
`closedBall (z c') (R c' / 2)` by a factor `μ` with `‖μ‖ ≤ B` and `g c i w = μ * g c' i w'` for
all `i`. If `B ^ k ≤ 2 ^ m`, then the homogeneous forms of degree `k` in the kernel of a linear
map to `ℂ ^ (C × (Fin t → Fin (m + 1)))` vanish at `(g c i w)ᵢ` for every point `w` of every
ball. -/
theorem exists_kernel_le_vanishing (z : C → Fin t → ℂ) (R : C → ℝ) (hR : ∀ c, 0 < R c)
    (g : C → Fin r → (Fin t → ℂ) → ℂ)
    (hg : ∀ c i, ∀ w ∈ closedBall (z c) (R c), AnalyticAt ℂ (g c i) w) (B : ℝ)
    (htr : ∀ c, ∀ w ∈ closedBall (z c) (R c), ∃ c', ∃ w' ∈ closedBall (z c') (R c' / 2),
      ∃ μ : ℂ, ‖μ‖ ≤ B ∧ ∀ i, g c i w = μ * g c' i w')
    (k m : ℕ) (hkm : B ^ k ≤ 2 ^ m) :
    ∃ T : MvPolynomial (Fin r) ℂ →ₗ[ℂ] (C × (Fin t → Fin (m + 1)) → ℂ),
      ∀ Q : MvPolynomial (Fin r) ℂ, Q.IsHomogeneous k → T Q = 0 →
        ∀ c, ∀ w ∈ closedBall (z c) (R c), eval (fun i => g c i w) Q = 0 := by
  set F : MvPolynomial (Fin r) ℂ → C → (Fin t → ℂ) → ℂ :=
    fun P c w => eval (fun i => g c i w) P with hF
  have hFana : ∀ P c, ∀ w ∈ closedBall (z c) (R c), AnalyticAt ℂ (F P c) w :=
    fun P c w hw => analyticAt_eval (fun i => hg c i w hw) P
  have hFa : ∀ P c, AnalyticAt ℂ (F P c) (z c) :=
    fun P c => hFana P c (z c) (mem_closedBall_self (hR c).le)
  -- the iterated derivative at a centre, as a linear function of the polynomial
  let Lm : ∀ (m' : ℕ) (c : C), MvPolynomial (Fin r) ℂ →ₗ[ℂ]
      ContinuousMultilinearMap ℂ (fun _ : Fin m' => Fin t → ℂ) ℂ := fun m' c =>
    { toFun := fun P => iteratedFDeriv ℂ m' (F P c) (z c)
      map_add' := fun P Q => by
        have h : F (P + Q) c = F P c + F Q c := by
          funext w
          simp [hF]
        rw [h, iteratedFDeriv_add_apply (hFa P c).contDiffAt (hFa Q c).contDiffAt]
      map_smul' := fun a P => by
        have h : F (a • P) c = a • F P c := by
          funext w
          simp [hF, smul_eval]
        rw [h, iteratedFDeriv_const_smul_apply (hFa P c).contDiffAt, RingHom.id_apply] }
  let T : MvPolynomial (Fin r) ℂ →ₗ[ℂ] (C × (Fin t → Fin (m + 1)) → ℂ) :=
    LinearMap.pi fun cd : C × (Fin t → Fin (m + 1)) =>
      (lcoeff ℂ (Finsupp.equivFunOnFinite.symm fun i => (cd.2 i : ℕ))) ∘ₗ
        (diagonalPolynomial t (∑ i, (cd.2 i : ℕ))) ∘ₗ (Lm (∑ i, (cd.2 i : ℕ)) cd.1)
  refine ⟨T, fun P hP hT => ?_⟩
  -- vanishing of the low-order diagonal derivatives at the centres
  have hvan : ∀ c : C, ∀ m' ≤ m, ∀ v : Fin t → ℂ,
      iteratedFDeriv ℂ m' (F P c) (z c) (fun _ => v) = 0 := by
    intro c m' hm v
    have hpoly : diagonalPolynomial t m' (Lm m' c P) = 0 := by
      ext d'
      rw [show (0 : MvPolynomial (Fin t) ℂ).coeff d' = 0 by simp]
      by_contra hne
      have hdeg : ∑ i, d' i = m' := by
        rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
        exact isHomogeneous_diagonalPolynomial _ hne
      have hle : ∀ i, d' i < m + 1 := fun i => by
        have : d' i ≤ ∑ i, d' i := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
        omega
      let d : Fin t → Fin (m + 1) := fun i => ⟨d' i, hle i⟩
      have hd : Finsupp.equivFunOnFinite.symm (fun i => (d i : ℕ)) = d' := by
        ext i
        simp [d]
      have hsum : ∑ i, (d i : ℕ) = m' := hdeg
      have h := congrFun hT (c, d)
      have key : ∀ m'', m'' = m' → (diagonalPolynomial t m'' (Lm m'' c P)).coeff d' =
          (diagonalPolynomial t m' (Lm m' c P)).coeff d' := by
        rintro _ rfl
        rfl
      apply hne
      rw [← key _ hsum, ← hd]
      simpa [T] using h
    have h := eval_diagonalPolynomial (Lm m' c P) v
    rw [hpoly, map_zero] at h
    exact h.symm
  rcases isEmpty_or_nonempty C with hC | hC
  · exact fun c => isEmptyElim c
  -- the maximum of the local functions on the half balls
  have hcont : ∀ c : C, ContinuousOn (fun w => ‖F P c w‖) (closedBall (z c) (R c / 2)) :=
    fun c w hw => (hFana P c w (closedBall_subset_closedBall
      (half_le_self (hR c).le) hw)).continuousAt.norm.continuousWithinAt
  choose w hw hmax using fun c : C => (isCompact_closedBall (z c) (R c / 2)).exists_isMaxOn
    (nonempty_closedBall.mpr (half_pos (hR c)).le) (hcont c)
  obtain ⟨c₀, hc₀⟩ := Finite.exists_max fun c : C => ‖F P c (w c)‖
  set M := ‖F P c₀ (w c₀)‖ with hMdef
  have hMbound : ∀ c : C, ∀ x ∈ closedBall (z c) (R c / 2), ‖F P c x‖ ≤ M :=
    fun c x hx => (hmax c hx).trans (hc₀ c)
  have hM0 : 0 ≤ M := norm_nonneg _
  have hB0 : 0 ≤ B := by
    obtain ⟨-, -, -, μ, hμ, -⟩ := htr c₀ (z c₀) (mem_closedBall_self (hR c₀).le)
    exact (norm_nonneg μ).trans hμ
  -- the value at a point of a ball is a transition factor times a value on a half ball
  have heval : ∀ c, ∀ x ∈ closedBall (z c) (R c), ∃ c', ∃ w' ∈ closedBall (z c') (R c' / 2),
      ∃ μ : ℂ, ‖μ‖ ≤ B ∧ F P c x = μ ^ k * F P c' w' := by
    intro c x hx
    obtain ⟨c', w', hw', μ, hμ, hgμ⟩ := htr c x hx
    refine ⟨c', w', hw', μ, hμ, ?_⟩
    have h : (fun i => g c i x) = μ • fun i => g c' i w' := by
      funext i
      rw [Pi.smul_apply, smul_eq_mul, hgμ i]
    simp only [hF]
    rw [h, eval_smul_of_isHomogeneous hP]
  have htrans : ∀ c : C, ∀ x ∈ closedBall (z c) (R c), ‖F P c x‖ ≤ B ^ k * M := by
    intro c x hx
    obtain ⟨c', w', hw', μ, hμ, he⟩ := heval c x hx
    rw [he, norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hμ k) (hMbound c' w' hw')
      (norm_nonneg _) (pow_nonneg hB0 k)
  have hhalf : ∀ c : C, ∀ x ∈ closedBall (z c) (R c / 2), ‖F P c x‖ ≤ M / 2 := by
    intro c x hx
    have hS := norm_le_mul_div_pow_of_iteratedFDeriv_eq_zero (F := F P c) (hR c) (hFana P c)
      (n := m + 1) (Nat.succ_ne_zero m) (fun m' hm' v => hvan c m' (Nat.lt_succ_iff.mp hm') v)
      (M := B ^ k * M) (fun y hy => htrans c y (sphere_subset_closedBall hy))
      (closedBall_subset_closedBall (half_le_self (hR c).le) hx)
    have hq0 : 0 ≤ ‖x - z c‖ / R c := div_nonneg (norm_nonneg _) (hR c).le
    have hq : ‖x - z c‖ / R c ≤ 1 / 2 := by
      rw [div_le_iff₀ (hR c)]
      have := mem_closedBall.mp hx
      rw [dist_eq_norm] at this
      linarith
    calc ‖F P c x‖ ≤ B ^ k * M * (‖x - z c‖ / R c) ^ (m + 1) := hS
      _ ≤ 2 ^ m * M * (1 / 2) ^ (m + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hkm hM0) (pow_le_pow_left₀ hq0 hq _)
            (pow_nonneg hq0 _) (mul_nonneg (pow_nonneg (by norm_num) _) hM0)
      _ = M / 2 := by
        rw [pow_succ, div_pow, one_pow]
        field_simp
  have hMz : M = 0 := by
    have := hhalf c₀ (w c₀) (hw c₀)
    rw [← hMdef] at this
    linarith
  -- conclusion
  intro c x hx
  obtain ⟨c', w', hw', μ, -, he⟩ := heval c x hx
  have h0 : F P c' w' = 0 := norm_le_zero_iff.mp (hMz ▸ hMbound c' w' hw')
  change F P c x = 0
  rw [he, h0, mul_zero]

/-- The form `X₀ ^ (k - ∑ eᵢ) * ∏ X_{i+1} ^ eᵢ` attached to an exponent vector `e`. -/
def homogenization {n J : ℕ} (k : ℕ) (e : Fin (n + 1) → Fin (J + 1)) :
    MvPolynomial (Fin (n + 2)) ℂ :=
  X 0 ^ (k - ∑ i, (e i : ℕ)) * ∏ i, X i.succ ^ (e i : ℕ)

theorem isHomogeneous_homogenization {n J : ℕ} (k : ℕ) (hk : (n + 1) * J ≤ k)
    (e : Fin (n + 1) → Fin (J + 1)) : (homogenization k e).IsHomogeneous k := by
  have hsum : ∑ i, (e i : ℕ) ≤ k := by
    calc ∑ i, (e i : ℕ) ≤ ∑ _i : Fin (n + 1), J :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (e i).2
      _ = (n + 1) * J := by simp
      _ ≤ k := hk
  have h1 : (∏ i, X (R := ℂ) i.succ ^ (e i : ℕ)).IsHomogeneous (∑ i, 1 * (e i : ℕ)) :=
    IsHomogeneous.prod _ _ _ fun i _ => (isHomogeneous_X ℂ _).pow _
  have h2 := (isHomogeneous_X_pow (R := ℂ) (0 : Fin (n + 2)) (k - ∑ i, (e i : ℕ))).mul h1
  simp only [one_mul, Nat.sub_add_cancel hsum] at h2
  exact h2

theorem eval_homogenization {n J : ℕ} (k : ℕ) (hk : (n + 1) * J ≤ k)
    (e : Fin (n + 1) → Fin (J + 1)) (y : Fin (n + 2) → ℂ) (hy : y 0 ≠ 0) :
    eval y (homogenization k e) = y 0 ^ k * ∏ i, (y i.succ / y 0) ^ (e i : ℕ) := by
  have hsum : ∑ i, (e i : ℕ) ≤ k := by
    calc ∑ i, (e i : ℕ) ≤ ∑ _i : Fin (n + 1), J :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (e i).2
      _ = (n + 1) * J := by simp
      _ ≤ k := hk
  simp only [homogenization, map_mul, map_pow, eval_X, map_prod, div_pow, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [← Nat.sub_add_cancel hsum, pow_add, Nat.add_sub_cancel]
  field_simp

/-- **Dependence of ratios.** In the situation of `exists_kernel_le_vanishing` with `r = n + 2`
functions on balls in `ℂⁿ`, there is a nonzero polynomial in `n + 1` variables vanishing at the
ratios `g c (i + 1) w / g c 0 w` at every point `w` of every ball where `g c 0 w ≠ 0`. -/
theorem exists_ne_zero_eval_ratio_eq_zero {n : ℕ} (z : C → Fin n → ℂ) (R : C → ℝ)
    (hR : ∀ c, 0 < R c) (g : C → Fin (n + 2) → (Fin n → ℂ) → ℂ)
    (hg : ∀ c i, ∀ w ∈ closedBall (z c) (R c), AnalyticAt ℂ (g c i) w) (B : ℝ)
    (htr : ∀ c, ∀ w ∈ closedBall (z c) (R c), ∃ c', ∃ w' ∈ closedBall (z c') (R c' / 2),
      ∃ μ : ℂ, ‖μ‖ ≤ B ∧ ∀ i, g c i w = μ * g c' i w') :
    ∃ P : MvPolynomial (Fin (n + 1)) ℂ, P ≠ 0 ∧
      ∀ c, ∀ w ∈ closedBall (z c) (R c), g c 0 w ≠ 0 →
        eval (fun i => g c i.succ w / g c 0 w) P = 0 := by
  classical
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt |B| (one_lt_two : (1 : ℝ) < 2)
  set A := L * (n + 1) + 1 with hA
  set J := Fintype.card C * A ^ n with hJ
  set k := (n + 1) * J with hk
  set m := L * k with hm
  have hkm : B ^ k ≤ 2 ^ m := by
    calc B ^ k ≤ |B| ^ k := by
          rw [← abs_pow]
          exact le_abs_self _
      _ ≤ (2 ^ L) ^ k := pow_le_pow_left₀ (abs_nonneg _) hL.le k
      _ = 2 ^ m := by rw [← pow_mul]
  obtain ⟨T, hT⟩ := exists_kernel_le_vanishing z R hR g hg B htr k m hkm
  -- the linear map from coefficient vectors to the linear conditions
  let Φ : ((Fin (n + 1) → Fin (J + 1)) → ℂ) →ₗ[ℂ] (C × (Fin n → Fin (m + 1)) → ℂ) :=
    T ∘ₗ
    { toFun := fun a => ∑ e, a e • homogenization (n := n) (J := J) k e
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [smul_smul, Finset.smul_sum] }
  have hdim : Module.finrank ℂ (C × (Fin n → Fin (m + 1)) → ℂ) <
      Module.finrank ℂ ((Fin (n + 1) → Fin (J + 1)) → ℂ) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_pi,
      Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    have h1 : m + 1 ≤ A * (J + 1) := by
      rw [hm, hk, hA]
      nlinarith
    calc Fintype.card C * (m + 1) ^ n ≤ Fintype.card C * (A * (J + 1)) ^ n :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 n)
      _ = J * (J + 1) ^ n := by rw [hJ, mul_pow]; ring
      _ < (J + 1) * (J + 1) ^ n := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self J)
          (pow_pos (Nat.succ_pos J) n)
      _ = (J + 1) ^ (n + 1) := by ring
  obtain ⟨a, ha, ha0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hdim)
  rw [LinearMap.mem_ker] at ha
  set Q := ∑ e, a e • homogenization (n := n) (J := J) k e with hQ
  have hQT : T Q = 0 := ha
  have hQhom : Q.IsHomogeneous k := by
    rw [← mem_homogeneousSubmodule]
    exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _
      ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_homogenization k le_rfl e))
  set P : MvPolynomial (Fin (n + 1)) ℂ :=
    ∑ e, monomial (Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)) (a e) with hP
  have hPeval : ∀ x : Fin (n + 1) → ℂ, eval x P = ∑ e, a e * ∏ i, x i ^ (e i : ℕ) := by
    intro x
    simp only [hP, map_sum, eval_monomial]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp
  refine ⟨P, fun hP0 => ha0 ?_, fun c w hw h0 => ?_⟩
  · funext e
    have h := congrArg (fun p : MvPolynomial (Fin (n + 1)) ℂ =>
      p.coeff (Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ))) hP0
    rw [hP, coeff_sum, Finset.sum_eq_single e] at h
    · simpa using h
    · intro e' _ he'
      rw [coeff_monomial, ite_eq_right_iff]
      intro heq
      exfalso
      apply he'
      funext i
      apply Fin.ext
      have := DFunLike.congr_fun heq i
      simpa using this
    · simp
  · have hv := hT Q hQhom hQT c w hw
    rw [hQ, map_sum] at hv
    have hv' : g c 0 w ^ k * eval (fun i => g c i.succ w / g c 0 w) P = 0 := by
      rw [hPeval, Finset.mul_sum, ← hv]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [smul_eval, eval_homogenization k le_rfl e _ h0]
      ring
    exact (mul_eq_zero.mp hv').resolve_left (pow_ne_zero _ h0)

end Langlands.Analysis.SeveralComplex.LineBundleSectionCounting
