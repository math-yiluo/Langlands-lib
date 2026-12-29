import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialChart

/-! # Uniform Taylor estimates for inverse conjugation -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.Stationary

open Filter NormedSpace HarmonicAnalysis.UnitConjugation
open scoped Topology

universe f v

variable {A : Type v} [NormedRing A] [IsUltrametricDist A]

private theorem sub_bound {x y : A} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))

theorem comm_bound (x y : A) : ‖x * y - y * x‖ ≤ ‖x‖ * ‖y‖ :=
  sub_bound (norm_mul_le x y) ((norm_mul_le y x).trans_eq (mul_comm _ _))

private theorem norm_near_one_mul {u : A} (hu : ‖u - 1‖ < 1) (v : A) : ‖u * v‖ = ‖v‖ := by
  by_cases h : v = 0
  · simp [h]
  have hlt : ‖(u - 1) * v‖ < ‖v‖ :=
    (norm_mul_le _ _).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr h) hu)
  rw [show u * v = (u - 1) * v + v by rw [sub_mul, one_mul, sub_add_cancel],
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le]

variable (F : Type f) [NontriviallyNormedField F] [CharZero F] [NormedAlgebra F A]

omit [IsUltrametricDist A] in
private theorem remainder_identity (x z w u : A) (h : u * w = z * u) :
    let c := z * x - x * z
    let d := (2 : F)⁻¹ • (c * x - x * c)
    let s := u - (1 + x + (2 : F)⁻¹ • x ^ 2)
    u * (w - z - c - d) = z * s - s * z - (u - (1 + x)) * c - (u - 1) * d := by
  dsimp only
  simp only [sq, mul_sub, sub_mul, add_mul, mul_add, mul_one, one_mul, h, smul_mul_assoc,
    mul_smul_comm, smul_sub, mul_assoc]
  module

/-- Uniform control of the first three remainders in the inverse adjoint action. -/
structure ConjugationEstimate (D : ℝ) (x z w : A) : Prop where
  move : ‖w - z‖ ≤ ‖x‖ * ‖z‖
  linear : ‖w - z - (z * x - x * z)‖ ≤ D * ‖x‖ ^ 2 * ‖z‖
  quadratic : ‖w - z - (z * x - x * z) -
    (2 : F)⁻¹ • ((z * x - x * z) * x - x * (z * x - x * z))‖ ≤ D * ‖x‖ ^ 3 * ‖z‖

private theorem estimate {x z w u : A} (h : u * w = z * u) {D : ℝ} (hD : 1 ≤ D)
    (hhalf : ‖(2 : F)⁻¹‖ ≤ D) (hx : ‖x‖ < 1) (hu : ‖u - 1‖ ≤ ‖x‖)
    (hq : ‖u - (1 + x)‖ ≤ D * ‖x‖ ^ 2)
    (hc : ‖u - (1 + x + (2 : F)⁻¹ • x ^ 2)‖ ≤ D * ‖x‖ ^ 3) :
    ConjugationEstimate F D x z w := by
  have hD0 := zero_le_one.trans hD
  have hu' := hu.trans_lt hx
  let c := z * x - x * z
  have hcz : ‖c‖ ≤ ‖x‖ * ‖z‖ := (comm_bound z x).trans_eq (mul_comm _ _)
  constructor
  · rw [← norm_near_one_mul hu', mul_sub, h, show z * u - u * z =
        z * (u - 1) - (u - 1) * z by rw [mul_sub, sub_mul, one_mul, mul_one]; abel]
    exact (comm_bound _ _).trans ((mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans_eq
      (mul_comm _ _))
  · rw [← norm_near_one_mul hu', mul_sub, mul_sub, h]
    change ‖z * u - u * z - u * c‖ ≤ _
    rw [show z * u - u * z - u * c =
        z * (u - (1 + x)) - (u - (1 + x)) * z - (u - 1) * c by
          unfold c
          simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul]
          abel]
    apply sub_bound
    · exact (comm_bound _ _).trans ((mul_le_mul_of_nonneg_left hq (norm_nonneg _)).trans_eq
        (mul_comm _ _))
    · refine (norm_mul_le _ _).trans ?_
      calc
        _ ≤ ‖x‖ * (‖x‖ * ‖z‖) := mul_le_mul hu hcz (norm_nonneg _) (norm_nonneg _)
        _ = 1 * ‖x‖ ^ 2 * ‖z‖ := by ring
        _ ≤ _ := by gcongr
  · rw [← norm_near_one_mul hu', remainder_identity F x z w u h]
    apply sub_bound
    · apply sub_bound
      · exact (comm_bound _ _).trans ((mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans_eq
          (mul_comm _ _))
      · refine (norm_mul_le _ _).trans ((mul_le_mul hq hcz (norm_nonneg _) (by positivity)).trans_eq ?_)
        ring
    · have hd : ‖(2 : F)⁻¹ • (c * x - x * c)‖ ≤ D * (‖x‖ * ‖z‖ * ‖x‖) := by
        rw [norm_smul]
        exact mul_le_mul hhalf ((comm_bound _ _).trans
          (mul_le_mul_of_nonneg_right hcz (norm_nonneg _))) (norm_nonneg _) hD0
      refine (norm_mul_le _ _).trans ((mul_le_mul hu hd (norm_nonneg _) (norm_nonneg _)).trans_eq ?_)
      ring

/-- The constants and the exponential neighborhood are independent of `z`. -/
theorem conjugation_estimate [IsUltrametricDist F] [CompleteSpace A] :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ x : A in 𝓝 0, ∀ z w : A, exp x * w = z * exp x →
      ConjugationEstimate F D x z w := by
  have hr : 0 < (expSeries F A).radius := exponentialPositiveRadius F A
  have hf := hasFPowerSeriesAt_exp_zero_of_radius_pos hr
  obtain ⟨a, ha⟩ := (hf.isBigO_sub_partialSum_pow 2).bound
  obtain ⟨b, hb⟩ := (hf.isBigO_sub_partialSum_pow 3).bound
  let D := max (max 1 ‖(2 : F)⁻¹‖) (max a b)
  have hD : 1 ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have haD : a ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hbD : b ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D, hD, ?_⟩
  have ht : ∀ᶠ x : A in 𝓝 0, D * ‖x‖ < 1 :=
    (continuousAt_const.mul continuousAt_id.norm).eventually (gt_mem_nhds (by simp))
  filter_upwards [ha, hb, ht] with x hx hy hsmall
  have h2 : ‖exp x - (1 + x)‖ ≤ D * ‖x‖ ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right haD (sq_nonneg ‖x‖))
    simpa [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, expSeries_apply_eq] using hx
  have h3 : ‖exp x - (1 + x + (2 : F)⁻¹ • x ^ 2)‖ ≤ D * ‖x‖ ^ 3 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hbD (pow_nonneg (norm_nonneg _) 3))
    simpa [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, expSeries_apply_eq,
      Nat.factorial] using hy
  have h1 : ‖exp x - 1‖ ≤ ‖x‖ := by
    rw [show exp x - 1 = exp x - (1 + x) + x by abel]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h2.trans ?_) le_rfl)
    rw [sq, ← mul_assoc]
    exact mul_le_of_le_one_left (norm_nonneg _) hsmall.le
  intro z w h
  exact estimate F h hD ((le_max_right _ _).trans (le_max_left _ _))
    ((le_mul_of_one_le_left (norm_nonneg _) hD).trans_lt hsmall) h1 h2 h3

end Langlands.Endoscopy.LieKernel.Stationary
