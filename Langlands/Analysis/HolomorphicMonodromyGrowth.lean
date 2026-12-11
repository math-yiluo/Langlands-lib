import Langlands.Analysis.HolomorphicMonodromyAmplitude
import Langlands.Analysis.HolomorphicSystemPoleClearing

/-! # Growth and extension of the monodromy amplitude -/

noncomputable section

open Set Function
open scoped BigOperators Polynomial

set_option autoImplicit false

namespace Langlands.Analysis

private theorem norm_smeval_int_le (p : ℤ[X]) (s : ℂ) :
    ‖p.smeval s‖ ≤ (∑ n ∈ p.support, ‖(p.coeff n : ℂ)‖) *
      Real.exp ((p.natDegree : ℝ) * ‖s‖) := by
  rw [Polynomial.smeval_eq_sum, Polynomial.sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  rw [Polynomial.smul_pow, zsmul_eq_mul, norm_mul, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    ‖s‖ ^ n ≤ Real.exp ‖s‖ ^ n := by
      gcongr
      exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    _ = Real.exp ((n : ℝ) * ‖s‖) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp ((p.natDegree : ℝ) * ‖s‖) := by
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Polynomial.le_natDegree_of_mem_supp n hn) (norm_nonneg _))

private theorem exists_norm_choose_complex_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, ‖Ring.choose s n‖ ≤ C * Real.exp ((n : ℝ) * ‖s‖) := by
  let p : ℤ[X] := descPochhammer ℤ n
  let C := ‖((n.factorial : ℂ)⁻¹)‖ * ∑ k ∈ p.support, ‖(p.coeff k : ℂ)‖
  have hp : p.natDegree = n := descPochhammer_natDegree ℤ n
  refine ⟨C, mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _), ?_⟩
  intro s
  rw [Ring.choose_eq_smul, norm_smul]
  have h := norm_smeval_int_le p s
  rw [hp] at h
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

theorem exists_norm_monodromyBlockPower_le (χ : ℂ) (N : B) (d : ℕ) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ s : ℂ,
      ‖monodromyBlockPower χ N d s‖ ≤ C * Real.exp (K * ‖s‖) := by
  choose C hC hchoose using exists_norm_choose_complex_le
  let D := ∑ n ∈ Finset.range d, C n * ‖N ^ n‖
  have hD : 0 ≤ D := Finset.sum_nonneg fun n _ => mul_nonneg (hC n) (norm_nonneg _)
  refine ⟨D, ‖Complex.log χ‖ + d, hD, add_nonneg (norm_nonneg _) (Nat.cast_nonneg _), ?_⟩
  intro s
  have hexp : ‖Complex.exp (s * Complex.log χ)‖ ≤ Real.exp (‖Complex.log χ‖ * ‖s‖) := by
    rw [Complex.norm_exp, mul_comm ‖Complex.log χ‖ ‖s‖, ← norm_mul]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hpoly : ‖Langlands.Algebra.nilpotentBinomialPower N d s‖ ≤ D * Real.exp (d * ‖s‖) := by
    rw [Langlands.Algebra.nilpotentBinomialPower_eq_sum, show D = _ from rfl, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    rw [norm_smul, mul_right_comm (C n)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (hchoose n s).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hC n))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hn).le) (norm_nonneg _)
  rw [monodromyBlockPower, norm_smul]
  refine (mul_le_mul hexp hpoly (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [add_mul, Real.exp_add]
  ring

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] [NormedAlgebra ℂ B] in
private theorem norm_noncommProd_le (t : Finset ι) (f : ι → B)
    (hcomm : (↑t : Set ι).Pairwise (Commute on f)) :
    ‖t.noncommProd f hcomm‖ ≤ max 1 ‖(1 : B)‖ * ∏ i ∈ t, ‖f i‖ := by
  induction t using Finset.cons_induction_on with
  | empty => simpa only [Finset.noncommProd_empty, Finset.prod_empty, mul_one] using
      le_max_right (1 : ℝ) ‖(1 : B)‖
  | cons i t hi ih =>
    rw [Finset.noncommProd_cons, Finset.prod_cons]
    exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _))).trans_eq
      (by ring)

theorem exists_norm_monodromyTuplePower_le (χ : ι → ℂ) (N : ι → B) (d : ι → ℕ)
    (hcomm : ∀ i j, Commute (N i) (N j)) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ s : ι → ℂ,
      ‖monodromyTuplePower χ N d hcomm s‖ ≤ C * Real.exp (K * ‖s‖) := by
  choose C K hC hK hbound using fun i => exists_norm_monodromyBlockPower_le (χ i) (N i) (d i)
  have hmax : 0 ≤ max 1 ‖(1 : B)‖ := (norm_nonneg _).trans (le_max_right _ _)
  refine ⟨max 1 ‖(1 : B)‖ * ∏ i, C i, ∑ i, K i,
    mul_nonneg hmax (Finset.prod_nonneg fun i _ => hC i), Finset.sum_nonneg fun i _ => hK i, ?_⟩
  intro s
  unfold monodromyTuplePower
  refine (norm_noncommProd_le _ _ _).trans ?_
  rw [Finset.sum_mul, Real.exp_sum, mul_assoc, ← Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) ?_) hmax
  intro i _
  exact (hbound i (s i)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm s i) (hK i))) (hC i))

private theorem norm_logarithmicPeriodParameter_le (w : ι → ℂ)
    (him : ∀ i, |(w i).im| ≤ Real.pi) :
    ‖logarithmicPeriodParameter w‖ ≤
      ((∑ i, |(w i).re|) + Real.pi) / ‖(2 * Real.pi * Complex.I : ℂ)‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [logarithmicPeriodParameter, norm_div]
  exact div_le_div_of_nonneg_right ((Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (Finset.single_le_sum (fun j _ => abs_nonneg (w j).re) (Finset.mem_univ _))
      (him i))) (norm_nonneg _)

/-- At most exponential growth in the real logarithmic coordinates, uniformly
when the imaginary parts lie in `[-π, π]`. -/
def HasLogarithmicExponentialGrowth {E : Type*} [Norm E] (r : ι → ℝ)
    (F : (ι → ℂ) → E) : Prop :=
  ∃ C K : ℝ, 0 ≤ C ∧ ∀ w ∈ logarithmicDomain r, (∀ i, |(w i).im| ≤ Real.pi) →
    ‖F w‖ ≤ C * Real.exp (K * ∑ i, |(w i).re|)

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- On the bounded imaginary strip, the complex powers in the monodromy amplitude
increase the growth rate by a constant determined by the period operators. -/
theorem exists_norm_logarithmicMonodromyAmplitude_le
    (ev : (ι → ℂ) → V →L[ℂ] E) (χ : ι → ℂ) (N : ι → V →L[ℂ] V) (d : ι → ℕ)
    (hcomm : ∀ i j, Commute (N i) (N j)) :
    ∃ D a : ℝ, 0 ≤ D ∧ ∀ w : ι → ℂ, (∀ i, |(w i).im| ≤ Real.pi) →
      ‖logarithmicMonodromyAmplitude ev χ N d hcomm w‖ ≤
        ‖ev w‖ * (D * Real.exp (a * ∑ i, |(w i).re|)) := by
  obtain ⟨D, L, hD, hL, htuple⟩ := exists_norm_monodromyTuplePower_le χ N d hcomm
  let τ : ℂ := 2 * Real.pi * Complex.I
  let a := L / ‖τ‖
  refine ⟨D * Real.exp (a * Real.pi), a, mul_nonneg hD (Real.exp_pos _).le, fun w him => ?_⟩
  let S := ∑ i, |(w i).re|
  have ht : ‖monodromyTuplePower χ N d hcomm (-logarithmicPeriodParameter w)‖ ≤
      D * Real.exp (a * (S + Real.pi)) := by
    refine (htuple _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD)
    rw [norm_neg, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (norm_logarithmicPeriodParameter_le w him) hL
  calc
    ‖logarithmicMonodromyAmplitude ev χ N d hcomm w‖ ≤
        ‖ev w‖ * ‖monodromyTuplePower χ N d hcomm (-logarithmicPeriodParameter w)‖ :=
      (ev w).opNorm_comp_le _
    _ ≤ ‖ev w‖ * (D * Real.exp (a * (S + Real.pi))) :=
      mul_le_mul_of_nonneg_left ht (norm_nonneg _)
    _ = ‖ev w‖ * ((D * Real.exp (a * Real.pi)) * Real.exp (a * S)) := by
      rw [mul_add, Real.exp_add]
      ring

/-- If evaluation has at most exponential growth on the logarithmic strip, the
periodic amplitude extends holomorphically after multiplication by a monomial. -/
theorem exists_holomorphic_logarithmicMonodromyAmplitude [DecidableEq ι]
    {ev : (ι → ℂ) → V →L[ℂ] E} {r : ι → ℝ} (hr : ∀ i, r i ≤ 0)
    {χ : ι → ℂ} {N : ι → V →L[ℂ] V} {d : ι → ℕ}
    (hcomm : ∀ i j, Commute (N i) (N j)) (hN : ∀ i, N i ^ d i = 0)
    (hev : DifferentiableOn ℂ ev (logarithmicDomain r))
    (htranslate : ∀ w ∈ logarithmicDomain r, ∀ i : ι,
      ev (w + logarithmicPeriod (Pi.single i 1)) =
        (ev w).comp (monodromyBlockPower (χ i) (N i) (d i) 1))
    (hgrowth : HasLogarithmicExponentialGrowth r ev) :
    ∃ (m : ℕ) (Q : (ι → ℂ) → V →L[ℂ] E),
      DifferentiableOn ℂ Q (logarithmicPolydisc r) ∧
      ∀ w ∈ logarithmicDomain r, (Q (coordinateExp w)).comp
        (monodromyTuplePower χ N d hcomm (logarithmicPeriodParameter w)) =
          coordinateMonomial m (coordinateExp w) • ev w := by
  obtain ⟨C, K, hC, hgrowth⟩ := hgrowth
  obtain ⟨D, a, hD, htuple⟩ := exists_norm_logarithmicMonodromyAmplitude_le ev χ N d hcomm
  let F := logarithmicMonodromyAmplitude ev χ N d hcomm
  have hperiod : ∀ w ∈ logarithmicDomain r, ∀ n : ι → ℤ, F (w + logarithmicPeriod n) = F w :=
    fun _ hw n => logarithmicMonodromyAmplitude_periodic hcomm hN htranslate hw n
  have hbound w (hw : w ∈ logarithmicDomain r) (him : ∀ i, |(w i).im| ≤ Real.pi) :
      ‖F w‖ ≤ C * D * Real.exp ((K + a) * ∑ i, |(w i).re|) := by
    refine ((htuple w him).trans (mul_le_mul_of_nonneg_right (hgrowth w hw him)
      (mul_nonneg hD (Real.exp_pos _).le))).trans_eq ?_
    rw [add_mul, Real.exp_add]
    ring
  obtain ⟨m, Q, hQ, hQeq⟩ := exists_holomorphic_monomial_logarithmicDescent hr
    (mul_nonneg hC hD)
    (differentiableOn_logarithmicMonodromyAmplitude hcomm hev) hperiod hbound
  refine ⟨m, Q, hQ, fun w hw => ?_⟩
  rw [hQeq (mapsTo_coordinateExp r hw)]
  change (coordinateMonomial m (coordinateExp w) • (logarithmicDescent F (coordinateExp w))).comp
    (monodromyTuplePower χ N d hcomm (logarithmicPeriodParameter w)) = _
  rw [logarithmicDescent_coordinateExp hperiod hw,
    ContinuousLinearMap.smul_comp, logarithmicMonodromyAmplitude_comp hcomm hN]

end Langlands.Analysis
