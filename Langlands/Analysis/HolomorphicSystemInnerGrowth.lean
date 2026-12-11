import Langlands.Analysis.HolomorphicSystemEvaluation

/-! # Growth on inner logarithmic domains -/

noncomputable section

open Set

set_option autoImplicit false

namespace Langlands.Analysis

variable {ι E V : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Growth on inner logarithmic domains with one exponential rate. The multiplicative
constant may depend on the inner domain. -/
def HasUniformLogarithmicGrowthRate {W : Type*} [Norm W] (r : ι → ℝ)
    (F : (ι → ℂ) → W) : Prop :=
  ∃ K : ℝ, ∀ s : ι → ℝ, (∀ i, s i < r i) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ logarithmicDomain s, (∀ i, |(w i).im| ≤ Real.pi) →
      ‖F w‖ ≤ C * Real.exp (K * ∑ i, |(w i).re|)

/-- Continuous coefficients are uniformly bounded on each smaller closed polydisc. -/
theorem exists_bound_innerLogarithmicPolydisc
    (A : ι → (ι → ℂ) → E →L[ℂ] E) {r s : ι → ℝ} (hs : ∀ i, s i < r i)
    (hA : ∀ i, ContinuousOn (A i) (logarithmicPolydisc r)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ puncturedPolydisc s, ∀ i, ‖A i z‖ ≤ M := by
  let D : Set (ι → ℂ) := univ.pi (fun i => Metric.closedBall 0 (Real.exp (s i)))
  have hD : IsCompact D := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hDr : D ⊆ logarithmicPolydisc r := fun z hz i => by
    have hzi := hz i (mem_univ i)
    rw [Metric.mem_closedBall, dist_zero_right] at hzi
    exact hzi.trans_lt (Real.exp_lt_exp.mpr (hs i))
  choose M hM using fun i => hD.exists_bound_of_continuousOn ((hA i).mono hDr)
  refine ⟨∑ i, max 0 (M i), Finset.sum_nonneg (fun _ _ => le_max_left _ _), ?_⟩
  intro z hz i
  have hzD : z ∈ D := fun j _ => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hz j).2.le
  exact (hM i z hzD).trans ((le_max_right _ _).trans
    (Finset.single_le_sum (fun j _ => le_max_left 0 (M j)) (Finset.mem_univ _)))

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- The Grönwall exponent can be fixed using one inner domain. To reach a point
in a larger inner domain, the remaining real-coordinate displacement is uniformly bounded. -/
theorem hasUniformLogarithmicGrowthRate_restrictedSystemEvaluation
    {A : ι → (ι → ℂ) → E →L[ℂ] E} {r : ι → ℝ} (hr : ∀ i, r i ≤ 0)
    (hA : ∀ i, ContinuousOn (A i) (logarithmicPolydisc r))
    (φ : V →ₗ[ℂ] restrictedHolomorphicSystemSolutions
      (fun i w => A i (coordinateExp w)) (logarithmicDomain r)) :
    HasUniformLogarithmicGrowthRate r (restrictedSystemEvaluation φ) := by
  let s₀ (i : ι) := r i - 1
  let x : ι → ℂ := fun i => ((r i - 2 : ℝ) : ℂ)
  obtain ⟨M₀, hM₀, hA₀⟩ := exists_bound_innerLogarithmicPolydisc A
    (s := s₀) (fun i => sub_lt_self _ zero_lt_one) hA
  let K := (Fintype.card ι : ℝ) * M₀
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) hM₀
  have hmono {s : ι → ℝ} (hs : ∀ i, s i < r i) :
      logarithmicDomain s ⊆ logarithmicDomain r :=
    fun _ hw i => (hw i).trans (hs i)
  have hx₀ : x ∈ logarithmicDomain s₀ := fun i => by
    change (((r i - 2 : ℝ) : ℂ)).re < r i - 1
    rw [Complex.ofReal_re]
    linarith
  have hx : x ∈ logarithmicDomain r := hmono (fun i => sub_lt_self _ zero_lt_one) hx₀
  refine ⟨K, fun s hs => ?_⟩
  obtain ⟨M, hM, hAs⟩ := exists_bound_innerLogarithmicPolydisc A hs hA
  let C := ‖restrictedSystemEvaluation φ x‖ * Real.exp (K * Real.pi) *
    Real.exp ((Fintype.card ι : ℝ) * M * 2)
  refine ⟨C, by dsimp [C]; positivity, fun w hw him => ?_⟩
  let y (i : ι) : ℂ := ⟨min (w i).re (r i - 2), (w i).im⟩
  have hy₀ : y ∈ logarithmicDomain s₀ := fun i =>
    (min_le_right _ _).trans_lt (by dsimp [s₀]; linarith)
  have hys : y ∈ logarithmicDomain s := fun i =>
    (min_le_left _ _).trans_lt (hw i)
  have hxy := (convex_logarithmicDomain s₀).segment_subset hx₀ hy₀
  have hyw := (convex_logarithmicDomain s).segment_subset hys hw
  have hb₀ := norm_restrictedSystemEvaluation_le φ hx (hmono hs hys)
    (hxy.trans (hmono (fun i => sub_lt_self _ zero_lt_one)))
    (fun z hz i => hA₀ (coordinateExp z) (mapsTo_coordinateExp s₀ (hxy hz)) i)
  have hb := norm_restrictedSystemEvaluation_le φ (hmono hs hys) (hmono hs hw)
    (hyw.trans (hmono hs)) (fun z hz i => hAs (coordinateExp z) (mapsTo_coordinateExp s (hyw hz)) i)
  let S := ∑ i, |(w i).re|
  have hd₀ : ‖y - x‖ ≤ S + Real.pi := by
    refine (pi_norm_le_iff_of_nonneg (by dsimp [S]; positivity)).mpr fun i => ?_
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    change |(y i - x i).re| + |(y i - x i).im| ≤ S + Real.pi
    rw [Complex.sub_re, Complex.sub_im]
    simp only [x, Complex.ofReal_re, Complex.ofReal_im, sub_zero, y]
    apply add_le_add _ (him i)
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => abs_nonneg (w j).re) (Finset.mem_univ i))
    rw [abs_of_nonpos (sub_nonpos.mpr (min_le_right _ _))]
    apply le_trans _ (neg_le_abs (w i).re)
    have hwi := ((hw i).trans (hs i)).le.trans (hr i)
    rcases min_choice (w i).re (r i - 2) with h | h <;> rw [h] <;> linarith [hr i]
  have hd : ‖w - y‖ ≤ 2 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    change |(w i - y i).re| + |(w i - y i).im| ≤ 2
    rw [Complex.sub_re, Complex.sub_im]
    have hsub : 0 ≤ (w i).re - min (w i).re (r i - 2) := sub_nonneg.mpr (min_le_left _ _)
    simp only [y, sub_self, abs_zero, add_zero, abs_of_nonneg hsub]
    have hi := (hw i).trans (hs i)
    rcases min_choice (w i).re (r i - 2) with h | h <;> rw [h] <;> linarith
  have hK' : 0 ≤ (Fintype.card ι : ℝ) * M := mul_nonneg (Nat.cast_nonneg _) hM
  calc
    _ ≤ ‖restrictedSystemEvaluation φ y‖ * Real.exp ((Fintype.card ι : ℝ) * M * ‖w - y‖) := hb
    _ ≤ (‖restrictedSystemEvaluation φ x‖ * Real.exp (K * (S + Real.pi))) *
        Real.exp ((Fintype.card ι : ℝ) * M * 2) :=
      mul_le_mul
        (hb₀.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd₀ hK)) (norm_nonneg _)))
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hK'))
        (Real.exp_pos _).le (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    _ = C * Real.exp (K * S) := by
      rw [mul_add, Real.exp_add]
      dsimp [C]
      ring

end Langlands.Analysis
