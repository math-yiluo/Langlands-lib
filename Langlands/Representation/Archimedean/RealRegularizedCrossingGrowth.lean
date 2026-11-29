import Langlands.Representation.Archimedean.RealMultiplierParameterGrowth
import Langlands.Representation.Archimedean.RealRegularizedCrossingSymbols

/-! # Uniform mode growth of regularized crossing derivatives -/

noncomputable section

open Filter Metric Set
open scoped Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.RealRegularizedCrossingSymbols

open RealBlockMultiplier

private theorem eventually_denominator_ne_zero (ν : ℂ) (ε : ℤ) :
    ∀ᶠ w in 𝓝 ν, ∀ i : ℕ, choice ν ε ≠ some i → (ε : ℂ) + 2 * i + 1 + w ≠ 0 := by
  filter_upwards [eventually_isolated_integer ν] with w hw i hi hz
  have hroot : w = -((ε : ℂ) + 2 * i + 1) := eq_neg_of_add_eq_zero_right hz
  have hint : ((-(ε + 2 * (i : ℤ) + 1) : ℤ) : ℂ) = -((ε : ℂ) + 2 * i + 1) := by
    push_cast
    rfl
  have hν : ν = -((ε : ℂ) + 2 * i + 1) :=
    (hw _ (hroot.trans hint.symm)).symm.trans hroot
  have hc := validChoice ν ε
  cases he : choice ν ε with
  | none =>
    rw [he] at hc
    exact hc i hν
  | some l =>
    rw [he] at hc
    change ν = -((ε : ℂ) + 2 * l + 1) at hc
    have hre := congrArg Complex.re (hc.symm.trans hν)
    simp at hre
    exact hi (he.trans (congrArg some hre))

private theorem analytic_norm_extend (ε j : ℤ) {f : ℂ → ℕ → ℂ} {w : ℂ}
    (ha : ∀ l, AnalyticAt ℂ (fun z => f z l) w) :
    AnalyticAt ℂ (fun z => extend ((-1 : ℂ) ^ ε.natAbs) (f z) j) w ∧
      ‖extend ((-1 : ℂ) ^ ε.natAbs) (f w) j‖ = ‖f w (j.natAbs / 2)‖ := by
  by_cases hj : 0 ≤ j
  · simpa only [extend_of_nonneg hj, and_true] using ha (j.natAbs / 2)
  · have hj' : j < 0 := lt_of_not_ge hj
    constructor
    · simp only [extend_of_neg hj']
      exact analyticAt_const.mul (ha _)
    · simp only [extend_of_neg hj', norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- All regularized modes are analytic on one closed disk and have a common
polynomial bound throughout that disk. -/
theorem exists_symbol_bound_on_disk (ν : ℂ) {ε : ℤ} (hε : 0 ≤ ε) (b : ℂ) :
    ∃ (R B : ℝ) (d : ℕ), 0 < R ∧ 0 ≤ B ∧
      ∀ z ∈ closedBall (0 : ℂ) R, ∀ j : ℤ,
        AnalyticAt ℂ (fun u => symbol ν ε b u j) z ∧
          ‖symbol ν ε b z j‖ ≤ B * ((j.natAbs : ℝ) + 1) ^ d := by
  let w : ℂ → ℂ := fun z => ν + b * z
  have hw : Continuous w := continuous_const.add (continuous_const.mul continuous_id)
  have hw₀ : Tendsto w (𝓝 0) (𝓝 ν) := by
    simpa only [ContinuousAt, w, mul_zero, add_zero] using hw.continuousAt (x := 0)
  obtain ⟨R, hR, hsep⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hw₀.eventually (eventually_denominator_ne_zero ν ε))
  let Q := w '' closedBall (0 : ℂ) R
  have hQ : IsCompact Q := (isCompact_closedBall _ _).image hw
  have hden (u : ℂ) (hu : u ∈ Q) (i : ℕ) (hi : choice ν ε ≠ some i) :
      (ε : ℂ) + 2 * i + 1 + u ≠ 0 := by
    obtain ⟨z, hz, rfl⟩ := hu
    exact hsep hz i hi
  let f (u : ℂ) : ℕ → ℂ := match choice ν ε with
    | none => genericSeq u ε
    | some l => regularizedSeq u ε l
  have hseq : (∀ u ∈ Q, ∀ m, AnalyticAt ℂ (fun z => f z m) u) ∧
      (∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ u ∈ Q, ∀ m, ‖f u m‖ ≤ C * ((m : ℝ) + 1) ^ d) := by
    cases hc : choice ν ε with
    | none =>
      have hn u hu i := hden u hu i (by simp [hc])
      exact ⟨fun u hu m => by
          simpa only [f, hc] using analyticAt_genericSeq ε m (fun i _ => hn u hu i),
        by simpa only [f, hc] using exists_uniform_genericSeq_bound hε hQ hn⟩
    | some l =>
      have hn u hu i (hi : i ≠ l) := hden u hu i (by simpa [hc] using Ne.symm hi)
      exact ⟨fun u hu m => by
          simpa only [f, hc] using analyticAt_regularizedSeq ε l m (fun i _ hi => hn u hu i hi),
        by simpa only [f, hc] using exists_uniform_regularizedSeq_bound hε l hQ hn⟩
  obtain ⟨C, d, hC, hbound⟩ := hseq.2
  let a := (b ^ poleOrder ν ε)⁻¹
  refine ⟨R, ‖a‖ * C, d, hR, mul_nonneg (norm_nonneg _) hC, fun z hz j => ?_⟩
  have hzQ : w z ∈ Q := ⟨z, hz, rfl⟩
  have haff : AnalyticAt ℂ w z := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have heq : (fun u => symbol ν ε b u j) =
      fun u => a * parityRestrict ε (extend ((-1 : ℂ) ^ ε.natAbs) (f (w u))) j := by
    funext u
    cases hc : choice ν ε <;>
      simp only [symbol, RealInducedSwapRegularizedFamily.multiplier, hc,
        genericMultiplier, regularizedMultiplier, a, f, w]
  have hex := analytic_norm_extend ε j (hseq.1 (w z) hzQ)
  constructor
  · rw [heq]
    exact analyticAt_const.mul (analyticAt_parityRestrict (hex.1.comp haff))
  · rw [congrFun heq z, norm_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg a)
    by_cases hj : Even (j - ε)
    · rw [parityRestrict_of_even _ hj, hex.2]
      refine (hbound (w z) hzQ _).trans (mul_le_mul_of_nonneg_left ?_ hC)
      have hmode : ((j.natAbs / 2 : ℕ) : ℝ) ≤ (j.natAbs : ℝ) := by
        exact_mod_cast Nat.div_le_self j.natAbs 2
      exact pow_le_pow_left₀ (by positivity) (add_le_add hmode le_rfl) d
    · rw [parityRestrict_of_not_even _ hj, norm_zero]
      positivity

/-- The Cauchy bound for all derivatives has a degree independent of the derivative order. -/
def RealRegularizedCrossingGrowthStatement : Prop :=
  ∀ (ν : ℂ) (ε : ℤ) (b : ℂ), 0 ≤ ε →
    ∃ (R B : ℝ) (d : ℕ), 0 < R ∧ 0 ≤ B ∧ ∀ (m : ℕ) (j : ℤ),
      ‖iteratedDeriv m (fun u => symbol ν ε b u j) 0‖ ≤
        ((m.factorial : ℝ) * B / R ^ m) * ((j.natAbs : ℝ) + 1) ^ d

theorem realRegularizedCrossingGrowth : RealRegularizedCrossingGrowthStatement := by
  intro ν ε b hε
  obtain ⟨R, B, d, hR, hB, h⟩ := exists_symbol_bound_on_disk ν hε b
  refine ⟨R, B, d, hR, hB, fun m j => ?_⟩
  have hdiff : DiffContOnCl ℂ (fun z => symbol ν ε b z j) (ball 0 R) := by
    constructor
    · intro z hz
      exact (h z (ball_subset_closedBall hz) j).1.differentiableAt.differentiableWithinAt
    · intro z hz
      exact (h z (closure_ball_subset_closedBall hz) j).1.continuousAt.continuousWithinAt
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hR hdiff
    (fun z hz => (h z (sphere_subset_closedBall hz) j).2)).trans_eq ?_
  ring

end Langlands.Archimedean.RealRegularizedCrossingSymbols
