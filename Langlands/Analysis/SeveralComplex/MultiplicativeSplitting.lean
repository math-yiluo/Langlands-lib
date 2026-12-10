import Langlands.Analysis.SeveralComplex.DifferentiableAnalytic
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Multiplicative splitting from quantitative additive splitting -/

open Filter Metric Set
open scoped BigOperators Topology

namespace Langlands.Analysis.SeveralComplex

private theorem exists_analytic_limit_of_summable_differences
    {E A : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    {U : Set E} (hU : IsOpen U) {F : ℕ → E → A} (hF : ∀ n, AnalyticOnNhd ℂ (F n) U)
    {M : ℕ → ℝ} (hM : Summable M) (hbound : ∀ n x, x ∈ U → ‖F (n + 1) x - F n x‖ ≤ M n) :
    ∃ G : E → A, AnalyticOnNhd ℂ G U ∧ ∀ x ∈ U, Tendsto (fun n => F n x) atTop (𝓝 (G x)) := by
  let g (n : ℕ) (x : E) := F (n + 1) x - F n x
  have hg (n : ℕ) : AnalyticOnNhd ℂ (g n) U := fun x hx => (hF (n + 1) x hx).sub (hF n x hx)
  have hs (x : E) (hx : x ∈ U) : Summable (fun n => g n x) :=
    Summable.of_norm_bounded hM (fun n => hbound n x hx)
  refine ⟨fun x => (∑' n, g n x) + F 0 x, ?_, ?_⟩
  · apply analyticOnNhd_of_differentiableOn hU
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
    let s := r / 2
    have hspos : 0 < s := by dsimp [s]; positivity
    have hxball : x ∈ ball x s := mem_ball_self hspos
    have hsub (y : E) (hy : y ∈ ball x s) : closedBall y s ⊆ U := by
      intro z hz
      apply hball
      exact mem_ball.mpr ((dist_triangle z y x).trans_lt
        (by have hy' := mem_ball.mp hy; have hz' := mem_closedBall.mp hz; dsimp [s] at *; linarith))
    have hsub' (y : E) (hy : y ∈ ball x s) : y ∈ U :=
      hsub y hy (mem_closedBall_self hspos.le)
    have hderiv (n : ℕ) (y : E) (hy : y ∈ ball x s) :
        ‖fderiv ℂ (g n) y‖ ≤ M n / s := by
      have hMn : 0 ≤ M n := (norm_nonneg _).trans (hbound n x hx)
      refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hMn hspos.le) fun v => ?_
      calc
        ‖fderiv ℂ (g n) y v‖ ≤ M n * ‖v‖ / s :=
          norm_fderiv_apply_le_of_closedBall hU (hg n).differentiableOn hspos
            (hsub y hy) (fun z hz => hbound n z (hsub y hy hz)) v
        _ = (M n / s) * ‖v‖ := mul_div_right_comm _ _ _
    have hseries := hasFDerivAt_tsum_of_isPreconnected (hM.div_const s)
      (isOpen_ball (x := x) (ε := s)) (convex_ball x s).isPreconnected
      (fun n y hy => (hg n y (hsub' y hy)).differentiableAt.hasFDerivAt)
      hderiv hxball (hs x hx) hxball
    exact (hseries.add (hF 0 x hx).differentiableAt.hasFDerivAt).differentiableAt.differentiableWithinAt
  · intro x hx
    have h := (hs x hx).hasSum.tendsto_sum_nat.add tendsto_const_nhds (b := F 0 x)
    have htel (n : ℕ) : (∑ i ∈ Finset.range n, g i x) = F n x - F 0 x :=
      Finset.sum_range_sub (fun k => F k x) n
    simpa only [htel, sub_add_cancel] using h

section BanachAlgebra

variable {A : Type} [NormedRing A] [CompleteSpace A]

private theorem isUnit_one_add_of_norm_lt_one (a : A) (ha : ‖a‖ < 1) : IsUnit (1 + a) := by
  rw [← sub_neg_eq_add]
  exact (Units.oneSub (-a) (by rwa [norm_neg])).isUnit

private theorem norm_inverse_one_add_le_two (hn : ‖(1 : A)‖ ≤ 1) (a : A)
    (ha : ‖a‖ ≤ 1 / 2) : ‖Ring.inverse (1 + a)‖ ≤ 2 := by
  let b := Ring.inverse (1 + a)
  have hb : b * (1 + a) = 1 :=
    Ring.inverse_mul_cancel _ (isUnit_one_add_of_norm_lt_one a (ha.trans_lt (by norm_num)))
  rw [mul_add, mul_one] at hb
  have hb' : b = 1 - b * a := eq_sub_of_add_eq hb
  have hnorm : ‖b‖ ≤ 1 + ‖b‖ * (1 / 2) := calc
    ‖b‖ = ‖1 - b * a‖ := congrArg norm hb'
    _ ≤ ‖(1 : A)‖ + ‖b * a‖ := norm_sub_le _ _
    _ ≤ 1 + ‖b‖ * (1 / 2) :=
      add_le_add hn ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _)))
  linarith

variable [NormedAlgebra ℂ A]

private structure SplittingStep {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E → A) (L R : Set E) (bound distance : ℝ) where
  left : E → A
  right : E → A
  error : E → A
  analyticLeft : AnalyticOnNhd ℂ left L
  analyticRight : AnalyticOnNhd ℂ right R
  analyticError : AnalyticOnNhd ℂ error (L ∩ R)
  nearLeft : ∀ x ∈ L, ‖left x - 1‖ ≤ distance
  nearRight : ∀ x ∈ R, ‖right x - 1‖ ≤ distance
  smallError : ∀ x ∈ L ∩ R, ‖error x‖ ≤ bound
  equation : ∀ x ∈ L ∩ R, T x * right x = left x * (1 + error x)

/-- Quantitative additive splittings on decreasing neighborhoods give a multiplicative
splitting of a sufficiently small perturbation of the identity on the overlap. -/
theorem exists_mul_split_of_additive_splittings
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (hn : ‖(1 : A)‖ ≤ 1) {L R : ℕ → Set E} (hL : Antitone L) (hR : Antitone R)
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) (hUL : ∀ n, U ⊆ L n)
    (hVR : ∀ n, V ⊆ R n) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsplit : ∀ n (e : E → A), AnalyticOnNhd ℂ e (L n ∩ R n) →
      (∀ x ∈ L n ∩ R n, ‖e x‖ ≤ δ * (1 / 4 : ℝ) ^ n) →
      ∃ P Q : E → A,
        AnalyticOnNhd ℂ P (L (n + 1)) ∧ AnalyticOnNhd ℂ Q (R (n + 1)) ∧
        (∀ x ∈ L (n + 1) ∩ R (n + 1), e x = P x - Q x) ∧
        (∀ x ∈ L (n + 1), ‖P x‖ ≤ (1 / 2 : ℝ) ^ n / 8) ∧
        (∀ x ∈ R (n + 1), ‖Q x‖ ≤ (1 / 2 : ℝ) ^ n / 8))
    {T : E → A} (hT : AnalyticOnNhd ℂ T (L 0 ∩ R 0))
    (hsmall : ∀ x ∈ L 0 ∩ R 0, ‖T x - 1‖ ≤ δ) :
    ∃ P Q : E → A, AnalyticOnNhd ℂ P U ∧ AnalyticOnNhd ℂ Q V ∧
      (∀ x ∈ U, IsUnit (P x)) ∧ (∀ x ∈ V, IsUnit (Q x)) ∧
      ∀ x ∈ U ∩ V, T x * Q x = P x := by
  classical
  let η (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n / 8
  let near (n : ℕ) : ℝ := (1 - (1 / 2 : ℝ) ^ n) / 2
  let m (n : ℕ) : ℝ := δ * (1 / 4 : ℝ) ^ n
  have hη (n : ℕ) : η n ≤ 1 / 8 :=
    div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
  have hnear (n : ℕ) : near n ≤ 1 / 2 := by
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    dsimp [near]
    linarith
  have hnear_succ (n : ℕ) : near (n + 1) = near n + 2 * η n := by
    dsimp [near, η]
    rw [pow_succ]
    ring
  have hm (n : ℕ) : 0 ≤ m n := by dsimp [m]; positivity
  have hm_succ (n : ℕ) : m (n + 1) = m n / 4 := by
    dsimp [m]
    rw [pow_succ]
    ring
  let State (n : ℕ) := SplittingStep T (L n) (R n) (m n) (near n)
  let init : State 0 :=
    { left := fun _ => 1
      right := fun _ => 1
      error := fun x => T x - 1
      analyticLeft := analyticOnNhd_const
      analyticRight := analyticOnNhd_const
      analyticError := fun x hx => (hT x hx).sub analyticAt_const
      nearLeft := by simp [near]
      nearRight := by simp [near]
      smallError := by simpa [m] using hsmall
      equation := by simp }
  have advance (n : ℕ) (s : State n) : ∃ t : State (n + 1),
      (∀ x ∈ L (n + 1), ‖t.left x - s.left x‖ ≤ 2 * η n) ∧
      (∀ x ∈ R (n + 1), ‖t.right x - s.right x‖ ≤ 2 * η n) := by
    obtain ⟨P, Q, hP, hQ, heq, hbP, hbQ⟩ := hsplit n s.error s.analyticError s.smallError
    have hLs : L (n + 1) ⊆ L n := hL (Nat.le_succ n)
    have hRs : R (n + 1) ⊆ R n := hR (Nat.le_succ n)
    have hEs : L (n + 1) ∩ R (n + 1) ⊆ L n ∩ R n := inter_subset_inter hLs hRs
    have hu (x : E) (hx : x ∈ L (n + 1)) : IsUnit (1 + P x) :=
      isUnit_one_add_of_norm_lt_one _ ((hbP x hx).trans_lt ((hη n).trans_lt (by norm_num)))
    let e (x : E) := Ring.inverse (1 + P x) * (s.error x * Q x)
    have he : AnalyticOnNhd ℂ e (L (n + 1) ∩ R (n + 1)) := by
      intro x hx
      exact ((analyticOnNhd_inverse _ (hu x hx.1)).comp
        (f := fun y => 1 + P y)
        (analyticAt_const.add (hP x hx.1))).mul
        ((s.analyticError x (hEs hx)).mul (hQ x hx.2))
    have heb (x : E) (hx : x ∈ L (n + 1) ∩ R (n + 1)) : ‖e x‖ ≤ m (n + 1) := by
      have hinv := norm_inverse_one_add_le_two hn (P x)
        ((hbP x hx.1).trans ((hη n).trans (by norm_num)))
      calc
        ‖e x‖ ≤ ‖Ring.inverse (1 + P x)‖ * ‖s.error x * Q x‖ := norm_mul_le _ _
        _ ≤ 2 * (m n * η n) := mul_le_mul hinv
          ((norm_mul_le _ _).trans
            (mul_le_mul (s.smallError x (hEs hx)) (hbQ x hx.2) (norm_nonneg _) (hm n)))
          (norm_nonneg _) (by norm_num)
        _ ≤ m (n + 1) := by
          rw [hm_succ]
          linarith only [mul_le_mul_of_nonneg_left (hη n) (hm n)]
    have hincrement {a b : A} (ha : ‖a - 1‖ ≤ near n) (hb : ‖b‖ ≤ η n) :
        ‖a * (1 + b) - a‖ ≤ 2 * η n := by
      have hna : ‖a‖ ≤ 2 := calc
        ‖a‖ = ‖(a - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ ‖a - 1‖ + ‖(1 : A)‖ := norm_add_le _ _
        _ ≤ 2 := by linarith only [ha, hnear n, hn]
      rw [mul_add, mul_one, add_sub_cancel_left]
      exact (norm_mul_le _ _).trans (mul_le_mul hna hb (norm_nonneg _) (by norm_num))
    have hnear' {a b : A} (ha : ‖a - 1‖ ≤ near n) (hb : ‖b‖ ≤ η n) :
        ‖a * (1 + b) - 1‖ ≤ near (n + 1) := by
      rw [hnear_succ n, ← sub_add_sub_cancel _ a (1 : A)]
      exact (norm_add_le _ _).trans (by linarith only [hincrement ha hb, ha])
    refine ⟨
      { left := fun x => s.left x * (1 + P x)
        right := fun x => s.right x * (1 + Q x)
        error := e
        analyticLeft := fun x hx => (s.analyticLeft x (hLs hx)).mul
          (analyticAt_const.add (hP x hx))
        analyticRight := fun x hx => (s.analyticRight x (hRs hx)).mul
          (analyticAt_const.add (hQ x hx))
        analyticError := he
        nearLeft := fun x hx => hnear' (s.nearLeft x (hLs hx)) (hbP x hx)
        nearRight := fun x hx => hnear' (s.nearRight x (hRs hx)) (hbQ x hx)
        smallError := heb
        equation := ?_ },
      fun x hx => hincrement (s.nearLeft x (hLs hx)) (hbP x hx),
      fun x hx => hincrement (s.nearRight x (hRs hx)) (hbQ x hx)⟩
    intro x hx
    have hfactor : (1 + s.error x) * (1 + Q x) = (1 + P x) * (1 + e x) := calc
      _ = 1 + P x + s.error x * Q x := by rw [heq x hx]; noncomm_ring
      _ = _ := by
        dsimp [e]
        rw [mul_add, mul_one, ← mul_assoc, Ring.mul_inverse_cancel _ (hu x hx.1), one_mul]
    rw [← mul_assoc (T x), s.equation x (hEs hx), mul_assoc (s.left x), hfactor,
      ← mul_assoc (s.left x)]
  let step (n : ℕ) (s : State n) : State (n + 1) := (advance n s).choose
  let run (n : ℕ) : State n := Nat.rec init step n
  have hleft (n : ℕ) (x : E) (hx : x ∈ U) : ‖(run (n + 1)).left x - (run n).left x‖ ≤ 2 * η n :=
    (advance n (run n)).choose_spec.1 x (hUL (n + 1) hx)
  have hright (n : ℕ) (x : E) (hx : x ∈ V) :
      ‖(run (n + 1)).right x - (run n).right x‖ ≤ 2 * η n :=
    (advance n (run n)).choose_spec.2 x (hVR (n + 1) hx)
  have hsum : Summable (fun n => 2 * η n) := by
    have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (hgeom.div_const 8).mul_left 2
  obtain ⟨P, hP, htP⟩ := exists_analytic_limit_of_summable_differences hU
    (fun n => (run n).analyticLeft.mono (hUL n)) hsum hleft
  obtain ⟨Q, hQ, htQ⟩ := exists_analytic_limit_of_summable_differences hV
    (fun n => (run n).analyticRight.mono (hVR n)) hsum hright
  have hunit {x : A} (hx : ‖x - 1‖ ≤ 1 / 2) : IsUnit x := by
    simpa only [add_sub_cancel] using
      (isUnit_one_add_of_norm_lt_one (x - 1) (hx.trans_lt (by norm_num)))
  refine ⟨P, Q, hP, hQ, ?_, ?_, ?_⟩
  · intro x hx
    apply hunit
    exact le_of_tendsto' (((htP x hx).sub_const 1).norm)
      (fun n => ((run n).nearLeft x (hUL n hx)).trans (hnear n))
  · intro x hx
    apply hunit
    exact le_of_tendsto' (((htQ x hx).sub_const 1).norm)
      (fun n => ((run n).nearRight x (hVR n hx)).trans (hnear n))
  · intro x hx
    have hmzero : Tendsto m atTop (𝓝 0) := by
      have hgeom := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1 / 4 : ℝ) by norm_num)
        (by norm_num)
      simpa only [m, mul_zero] using Tendsto.const_mul δ hgeom
    have hezero : Tendsto (fun n => (run n).error x) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => (run n).smallError x ⟨hUL n hx.1, hVR n hx.2⟩) hmzero
    apply tendsto_nhds_unique ((htQ x hx.2).const_mul (T x))
    have ht := (htP x hx.1).mul (hezero.const_add 1)
    simpa only [add_zero, mul_one, ← (run _).equation x ⟨hUL _ hx.1, hVR _ hx.2⟩] using ht

end BanachAlgebra

end Langlands.Analysis.SeveralComplex
