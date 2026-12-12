import Langlands.Analysis.MvPolynomialEvaluationSum

/-! # Bounds for polynomials from real evaluations -/

noncomputable section

open MvPolynomial

set_option autoImplicit false

namespace Langlands.Analysis

variable {σ : Type*} [Fintype σ]

private theorem norm_mvPolynomial_eval_le (p : MvPolynomial σ ℂ) {d : ℕ}
    (hd : p.totalDegree ≤ d) (x : σ → ℝ) :
    ‖p.eval (fun i => (x i : ℂ))‖ ≤
      (∑ m ∈ p.support, ‖p.coeff m‖) * (1 + ‖x‖) ^ d := by
  classical
  rw [eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [norm_mul, norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simp only [norm_pow, Complex.norm_real]
  calc
    ∏ i ∈ m.support, ‖x i‖ ^ m i ≤ ∏ i ∈ m.support, (1 + ‖x‖) ^ m i :=
      Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) _)
        (fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm x i).trans (by linarith)) _)
    _ = (1 + ‖x‖) ^ ∑ i ∈ m.support, m i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + ‖x‖) ^ d := pow_le_pow_right₀ (by linarith [norm_nonneg x])
      ((le_totalDegree hm).trans hd)

/-- Evaluations at a finite set of points of any nonempty real open set control
every polynomial of the given degree on all of real coordinate space. -/
theorem exists_mvPolynomial_eval_bound (d : ℕ) {U : Set (σ → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (m : ℕ) (pts : Fin m → U) (C : ℝ), 0 < C ∧
      ∀ p : MvPolynomial σ ℂ, p.totalDegree ≤ d → ∀ x : σ → ℝ,
        ‖p.eval (fun i => (x i : ℂ))‖ ≤
          C * (1 + ‖x‖) ^ d * ∑ j, ‖p.eval (fun i => ((pts j).val i : ℂ))‖ := by
  classical
  let D := restrictTotalDegree σ ℂ d
  let ev : MvPolynomial σ ℂ →ₗ[ℂ] (U → ℂ) :=
    LinearMap.pi fun x => (aeval fun i => (x.val i : ℂ)).toLinearMap
  have hev : Function.Injective ev := by
    intro p₁ p₂ hp
    exact mvPolynomial_eq_of_eval_eq_on_open hU hne (fun x hx => congrFun hp ⟨x, hx⟩)
  let W := D.map ev
  have : FiniteDimensional ℂ W := Module.Finite.map D ev
  obtain ⟨m, pts, ℓ, hℓ, hinterp⟩ := exists_interpolation W
  choose b hb hbEval using hℓ
  let B (j : Fin m) : ℝ := ∑ e ∈ (b j).support, ‖(b j).coeff e‖
  let C := 1 + ∑ j, B j
  have hB (j : Fin m) : 0 ≤ B j := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hC (j : Fin m) : B j ≤ C :=
    (Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ j)).trans (by
      dsimp [C]
      linarith)
  have hsum : 0 ≤ ∑ j, B j := Finset.sum_nonneg fun j _ => hB j
  refine ⟨m, pts, C, by dsimp [C]; linarith, ?_⟩
  intro p hp x
  have hpoly : p = ∑ j : Fin m, ev p (pts j) • b j := by
    apply hev
    funext y
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hbEval]
    exact hinterp _ ⟨p, (mem_restrictTotalDegree _ _ _).mpr hp, rfl⟩ y
  let e := eval (fun i => (x i : ℂ))
  have heval : e p = ∑ j, ev p (pts j) * e (b j) := by
    simpa [e, smul_eq_mul] using congrArg e hpoly
  change ‖e p‖ ≤ _
  rw [heval, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, mul_comm ‖ev p (pts j)‖]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (norm_mvPolynomial_eval_le (b j) ((mem_restrictTotalDegree _ _ _).mp (hb j)) x).trans
    (mul_le_mul_of_nonneg_right (hC j) (pow_nonneg (by positivity) _))

end Langlands.Analysis
