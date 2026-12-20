import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialChart
import Mathlib.Topology.MetricSpace.Contracting

/-! # The exponential on an ultrametric ball of the sharp radius -/

noncomputable section

open Filter Topology NormedSpace
open scoped NNReal ENNReal

namespace Langlands.Endoscopy.Weighted.LocalExp

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
  {A : Type*} [NormedRing A] [NormedAlgebra K A] [CompleteSpace A]
  {p : ℕ} {R : ℝ}

omit [CharZero K] in
theorem factorial_bound [Fact p.Prime] (hp : ∀ n : ℕ, p ∣ n ↔ ‖(n : K)‖ < 1)
    (hR : 0 < R) (hR1 : R ≤ 1) (he : R ^ (p - 1) = ‖(p : K)‖) (n : ℕ) :
    R ^ (n - 1) ≤ ‖(n.factorial : K)‖ := by
  by_cases h0 : n = 0
  · simp [h0]
  obtain ⟨a, m, hm, ha⟩ := Nat.exists_eq_pow_mul_and_not_dvd n.factorial_ne_zero p
    (Fact.out : p.Prime).ne_one
  have hmn : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  have hnorm : ‖(m : K)‖ = 1 := le_antisymm (IsUltrametricDist.norm_natCast_le_one K m)
    (not_lt.mp (fun h => hm ((hp m).2 h)))
  have h := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p h0
  rw [ha, padicValNat.mul (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) hmn,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm, add_zero] at h
  rw [ha, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, hnorm, mul_one, ← he, ← pow_mul]
  exact pow_le_pow_of_le_one hR.le hR1 (by omega)

variable (hR : 0 < R) (hR1 : R ≤ 1) (hb : ∀ n : ℕ, R ^ (n - 1) ≤ ‖(n.factorial : K)‖)

include hR hR1 hb in
omit [CompleteSpace A] [IsUltrametricDist K] in
theorem mem_exp_ball {x : A} (hx : ‖x‖ < R) : x ∈ Metric.eball 0 (expSeries K A).radius := by
  let r : ℝ≥0 := ⟨R, hR.le⟩
  have hbound (n : ℕ) : ‖expSeries K A n‖ * (r : ℝ) ^ n ≤ max (1 : ℝ) ‖(1 : A)‖ := by
    let C := max (1 : ℝ) ‖(1 : A)‖
    have hn : 0 < ‖(n.factorial : K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
    calc
      _ ≤ ‖(n.factorial : K)‖⁻¹ * C * R ^ n := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [expSeries, ← norm_inv]
        let m := ContinuousMultilinearMap.mkPiAlgebraFin K n A
        have hm : ‖m‖ ≤ C := ContinuousMultilinearMap.norm_mkPiAlgebraFin_le
        exact (m.opNorm_smul_le ((n.factorial : K)⁻¹)).trans
          (mul_le_mul_of_nonneg_left hm (norm_nonneg _))
      _ = R ^ n / ‖(n.factorial : K)‖ * C := by ring
      _ ≤ _ := by
        have h := (div_le_one₀ hn).mpr ((pow_le_pow_of_le_one hR.le hR1 (Nat.sub_le n 1)).trans (hb n))
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h (le_trans zero_le_one (le_max_left (1 : ℝ) ‖(1 : A)‖))
  apply lt_of_lt_of_le _ ((expSeries K A).le_radius_of_bound _ hbound)
  rw [edist_zero_right, enorm_eq_nnnorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
  exact hx

variable [IsUltrametricDist A]

omit [CompleteSpace A] in
private theorem pow_sub_le {x y : A} {s : ℝ} (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) (n : ℕ) :
    ‖x ^ (n+1) - y ^ (n+1)‖ ≤ s ^ n * ‖x - y‖ := by
  have hs := (norm_nonneg _).trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1), pow_succ y (n+1),
      show x ^ (n+1) * x - y ^ (n+1) * y =
        x ^ (n+1) * (x-y) + (x ^ (n+1) - y ^ (n+1)) * y by noncomm_ring]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    refine max_le ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_pow_le' _ (Nat.succ_pos _)).trans (pow_le_pow_left₀ (norm_nonneg _) hx _))
      (norm_nonneg _))) ?_
    apply (norm_mul_le _ _).trans
    rw [pow_succ s, mul_right_comm _ s]
    exact mul_le_mul ih hy (norm_nonneg _) (by positivity)

include hR hR1 hb in
omit [IsUltrametricDist K] in
private theorem exp_tail_bound {x y : A} {s : ℝ} (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) (hs : s < R) :
    ‖(exp x - 1 - x) - (exp y - 1 - y)‖ ≤ (s/R) * ‖x-y‖ := by
  have h0 := (norm_nonneg _).trans hx
  have h (z : A) (hz : ‖z‖ ≤ s) :
      HasSum (fun n : ℕ => (((n+2).factorial : K)⁻¹) • z ^ (n+2)) (exp z - 1 - z) := by
    have hz' := expSeries_hasSum_exp_of_mem_ball' z (mem_exp_ball hR hR1 hb (hz.trans_lt hs))
    rw [← sub_add_eq_sub_sub, ← show (∑ i ∈ Finset.range 2, (i.factorial : K)⁻¹ • z ^ i) = 1 + z by
      simp [Finset.sum_range_succ]]
    exact (hasSum_nat_add_iff' 2).mpr hz'
  rw [← ((h x hx).sub (h y hy)).tsum_eq]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity)
  intro n
  rw [← smul_sub, norm_smul, norm_inv]
  have ha : R ^ (n+1) ≤ ‖((n+2).factorial : K)‖ := hb (n+2)
  calc
    _ ≤ (R ^ (n+1))⁻¹ * (s ^ (n+1) * ‖x - y‖) := by
      gcongr
      · exact pow_sub_le hx hy _
    _ = (s/R) ^ (n+1) * ‖x-y‖ := by rw [div_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_of_le_one (by positivity)
      ((div_le_one hR).mpr hs.le) (by omega)) (norm_nonneg _)

include hR hR1 hb in
omit [IsUltrametricDist K] in
theorem exists_exp_of_norm_sub_lt (y : A) (hy : ‖y - 1‖ < R) :
    ∃ x : A, ‖x‖ < R ∧ exp x = y := by
  let s := ‖y - 1‖
  let B := Metric.closedBall (0 : A) s
  let f : A → A := fun x => y - 1 - (exp x - 1 - x)
  have hs : 0 ≤ s := norm_nonneg _
  have hlt := (div_lt_one hR).mpr hy
  have hmem (z : A) : z ∈ B ↔ ‖z‖ ≤ s := by simp [B]
  have hmap : Set.MapsTo f B B := by
    intro z hz
    apply (hmem _).mpr
    dsimp only [f]
    rw [sub_eq_add_neg (y-1)]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    refine max_le le_rfl ?_
    rw [norm_neg]
    have h := exp_tail_bound hR hR1 hb ((hmem _).mp hz) (show ‖(0 : A)‖ ≤ s by simpa using hs) hy
    simp only [exp_zero, sub_self, sub_zero] at h
    exact h.trans ((mul_le_of_le_one_left (norm_nonneg _) hlt.le).trans ((hmem _).mp hz))
  have hcon : ContractingWith ⟨s/R, by positivity⟩ (hmap.restrict f B B) := by
    refine ⟨hlt, LipschitzWith.of_dist_le_mul fun x z => ?_⟩
    change dist (f x) (f z) ≤ (s/R) * dist (x : A) (z : A)
    rw [dist_eq_norm, dist_eq_norm, show f x - f z =
      -((exp (x : A) - 1 - (x : A)) - (exp (z : A) - 1 - (z : A))) by dsimp [f]; abel, norm_neg]
    exact exp_tail_bound hR hR1 hb ((hmem _).mp x.2) ((hmem _).mp z.2) hy
  obtain ⟨x, hx, hfix, _⟩ := ContractingWith.exists_fixedPoint'
    (Metric.isClosed_closedBall.isComplete) hmap hcon
    (Metric.mem_closedBall_self hs) (edist_ne_top _ _)
  refine ⟨x, ((hmem _).mp hx).trans_lt hy, ?_⟩
  change y - 1 - (exp x - 1 - x) = x at hfix
  exact sub_left_inj.mp (show exp x - 1 = y - 1 from by rw [sub_eq_iff_eq_add.mp hfix]; abel)

include hR hR1 hb in
omit [IsUltrametricDist A] in
theorem exp_nat_mul {x : A} (hx : ‖x‖ < R) (n : ℕ) :
    exp ((n : K) • x) = exp x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : ‖(n : K) • x‖ < R := by
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K n)).trans_lt hx
    rw [Nat.cast_succ, add_smul, one_smul, pow_succ, exp_add_of_commute_of_mem_ball
      ((Commute.refl x).smul_left _) (mem_exp_ball hR hR1 hb hn) (mem_exp_ball hR hR1 hb hx), ih]

include hR hR1 hb in
omit [IsUltrametricDist A] in
theorem exp_scaled_limit {x : A} (hx : ‖x‖ < R) [Fact p.Prime] (hp : ‖(p : K)‖ < 1) :
    Tendsto (fun n : ℕ => ((p : K) ^ n)⁻¹ • (exp x ^ (p ^ n) - 1)) atTop (𝓝 x) := by
  have hpp : 0 < ‖(p : K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have ht : Tendsto (fun n : ℕ => ‖((p : K) ^ n)⁻¹‖) atTop atTop := by
    simp only [norm_inv, norm_pow, ← inv_pow]
    exact tendsto_pow_atTop_atTop_of_one_lt (one_lt_inv₀ hpp |>.mpr hp)
  have hder := hasStrictFDerivAt_exp_zero_of_radius_pos
    (HarmonicAnalysis.UnitConjugation.exponentialPositiveRadius K A)
  have h := hder.hasFDerivAt.lim x ht
  simp only [inv_inv, zero_add, exp_zero, one_apply_eq_self] at h
  simpa only [← exp_nat_mul hR hR1 hb hx, Nat.cast_pow] using h

end Langlands.Endoscopy.Weighted.LocalExp
