import Langlands.Covering.KazhdanPatterson.KPComplexOpenCellJacquet

/-!
# Open-cell Jacquet integrals with a continuous phase

The open-cell construction gives a smooth flat family with an entire Jacquet integral for
any continuous phase on the complex root coordinates. If the phase is nonzero at the origin,
the family can be chosen to give a nonzero integral at a prescribed inducing parameter.
-/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate ContDiff

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPComplexOpenCell

open Langlands.GeneralLinear (InversionRoot)

local notation "Coords[" r "]" => (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ)

variable {r : ℕ}

/-- The value of the section at `w₀⁻¹ n(x)` multiplied by the chosen phase. -/
def phaseJacquetIntegrand (ψ : Coords[r] → ℂ) (F : Langlands.GeneralLinear r ℂ → ℂ)
    (x : Coords[r]) : ℂ :=
  ψ x * F (jacquetPoint x)

/-- The Jacquet integral in the root coordinates, for a specified phase and measure. -/
def phaseJacquetIntegral (μ : Measure (Coords[r])) (ψ : Coords[r] → ℂ)
    (F : Langlands.GeneralLinear r ℂ → ℂ) : ℂ :=
  ∫ x, phaseJacquetIntegrand ψ F x ∂μ

private theorem jacquetCharacter_ne_zero (x : Coords[r]) : jacquetCharacter x ≠ 0 := by
  unfold jacquetCharacter
  exact (map_ne_zero (starRingEnd ℂ)).mpr (Circle.coe_ne_zero _)

private def phaseWeight (ψ : Coords[r] → ℂ) (k : Fin r → ℤ) (ε : Fin r → ℝ)
    (s : Fin r → ℂ) (x : Coords[r]) : ℂ :=
  (ψ x / jacquetCharacter x) * jacquetWeight k ε s x

private theorem phaseJacquetIntegrand_openCellSection (ψ : Coords[r] → ℂ)
    (k : Fin r → ℤ) (ε : Fin r → ℝ) (f : Coords[r] → ℝ) (s : Fin r → ℂ)
    (x : Coords[r]) :
    phaseJacquetIntegrand ψ (openCellSection k ε f s) x =
      (f x : ℂ) * phaseWeight ψ k ε s x := by
  have h := jacquetIntegrand_openCellSection k ε f s x
  rw [jacquetIntegrand_eq] at h
  unfold phaseJacquetIntegrand phaseWeight
  calc
    ψ x * openCellSection k ε f s (jacquetPoint x) =
        (ψ x / jacquetCharacter x) *
          (jacquetCharacter x * openCellSection k ε f s (jacquetPoint x)) := by
      rw [← mul_assoc, div_mul_cancel₀ _ (jacquetCharacter_ne_zero x)]
    _ = _ := by rw [h, mul_left_comm]

private theorem continuous_phaseWeight {ψ : Coords[r] → ℂ} (hψ : Continuous ψ)
    (k : Fin r → ℤ) (ε : Fin r → ℝ) :
    Continuous fun q : (Fin r → ℂ) × Coords[r] => phaseWeight ψ k ε q.1 q.2 :=
  ((hψ.comp continuous_snd).div (continuous_jacquetCharacter.comp continuous_snd)
    (fun q => jacquetCharacter_ne_zero q.2)).mul (continuous_jacquetWeight k ε)

private theorem continuous_phaseWeight_right {ψ : Coords[r] → ℂ} (hψ : Continuous ψ)
    (k : Fin r → ℤ) (ε : Fin r → ℝ) (s : Fin r → ℂ) :
    Continuous (phaseWeight ψ k ε s) :=
  (continuous_phaseWeight hψ k ε).comp (continuous_const.prodMk continuous_id)

/-- The compact bump gives convergence at every parameter and an entire Jacquet integral. -/
theorem phaseJacquetIntegral_openCellSection (μ : Measure (Coords[r])) [IsLocallyFiniteMeasure μ]
    {ψ : Coords[r] → ℂ} (hψ : Continuous ψ) (k : Fin r → ℤ) (ε : Fin r → ℝ)
    (f : ContDiffBump (0 : Coords[r])) :
    (∀ s, Integrable (phaseJacquetIntegrand ψ (openCellSection k ε f s)) μ) ∧
      Differentiable ℂ (fun s => phaseJacquetIntegral μ ψ (openCellSection k ε f s)) := by
  have hF := phaseJacquetIntegrand_openCellSection ψ k ε f
  have h := Langlands.Analysis.dominatedHolomorphicIntegral (E := Fin r → ℂ) (α := Coords[r])
    μ Set.univ (fun s => phaseJacquetIntegrand ψ (openCellSection k ε f s)) ?_ ?_ ?_
  · exact ⟨fun s => h.1 s (Set.mem_univ s), differentiableOn_univ.mp h.2⟩
  · intro s
    rw [show phaseJacquetIntegrand ψ (openCellSection k ε f s) =
      (fun x => (f x : ℂ) * phaseWeight ψ k ε s x) from funext (hF s)]
    exact ((Complex.continuous_ofReal.comp f.continuous).mul
      (continuous_phaseWeight_right hψ k ε s)).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    simp only [hF, phaseWeight]
    exact (((differentiable_jacquetWeight k ε x).const_mul _).const_mul _).differentiableOn
  · intro p _
    obtain ⟨C, hC⟩ := ((isCompact_closedBall p 2).prod
      (isCompact_closedBall (0 : Coords[r]) f.rOut)).exists_bound_of_continuousOn
        (continuous_phaseWeight hψ k ε).continuousOn
    refine ⟨1, one_pos, Set.subset_univ _, fun x => C * f x, f.integrable.const_mul C,
      Eventually.of_forall fun x q hq => ?_⟩
    rw [hF, norm_mul, Complex.norm_real, Real.norm_of_nonneg f.nonneg, mul_comm]
    by_cases hx : f x = 0
    · simp [hx]
    · have hxs : x ∈ Function.support f := hx
      rw [f.support_eq] at hxs
      have hq' : q ∈ Metric.closedBall p 2 :=
        Metric.ball_subset_closedBall (by rwa [mul_one] at hq)
      exact mul_le_mul_of_nonneg_right
        (hC (q, x) ⟨hq', Metric.ball_subset_closedBall hxs⟩) f.nonneg

private theorem phaseJacquetIntegral_ne_zero_of_near (μ : Measure (Coords[r]))
    [μ.IsAddHaarMeasure] {ψ : Coords[r] → ℂ} (hψ : Continuous ψ)
    (k : Fin r → ℤ) (ε : Fin r → ℝ) (s : Fin r → ℂ) (f : ContDiffBump (0 : Coords[r]))
    (hnear : ∀ x ∈ Metric.ball (0 : Coords[r]) f.rOut,
      ‖phaseWeight ψ k ε s x - phaseWeight ψ k ε s 0‖ < ‖phaseWeight ψ k ε s 0‖ / 2) :
    phaseJacquetIntegral μ ψ (openCellSection k ε f s) ≠ 0 := by
  intro h0
  let a := phaseWeight ψ k ε s 0
  let I := phaseJacquetIntegrand ψ (openCellSection k ε f s)
  have hint : Integrable (fun x => conj a * I x) μ :=
    ((phaseJacquetIntegral_openCellSection μ hψ k ε f).1 s).const_mul _
  have hre : ∫ x, (conj a * I x).re ∂μ = 0 := by
    have h := integral_re hint
    simp only [RCLike.re_to_complex] at h
    rw [h, integral_const_mul]
    change (conj a * phaseJacquetIntegral μ ψ (openCellSection k ε f s)).re = 0
    simp [h0]
  have hle : ∫ x, f x * (‖a‖ ^ 2 / 2) ∂μ ≤ ∫ x, (conj a * I x).re ∂μ := by
    refine integral_mono (f.integrable.mul_const _) ?_ fun x => ?_
    · simpa only [RCLike.re_to_complex] using hint.re
    · rw [show I x = _ from phaseJacquetIntegrand_openCellSection ψ k ε f s x,
        mul_left_comm, Complex.re_ofReal_mul]
      by_cases hx : f x = 0
      · simp [hx]
      · have hxs : x ∈ Function.support f := hx
        rw [f.support_eq] at hxs
        exact mul_le_mul_of_nonneg_left (half_sq_le_re_conj_mul (hnear x hxs)) f.nonneg
  have ha := hnear 0 (Metric.mem_ball_self f.rOut_pos)
  change ‖a - a‖ < ‖a‖ / 2 at ha
  rw [sub_self, norm_zero] at ha
  have hpos : 0 < ∫ x, f x * (‖a‖ ^ 2 / 2) ∂μ := by
    rw [integral_mul_const]
    exact mul_pos f.integral_pos (div_pos (pow_pos (by linarith) 2) two_pos)
  linarith

/-- A smooth flat family can be chosen so that the Jacquet integral with phase `ψ` is
entire and is nonzero at `s₀`. Only continuity and nonvanishing at the origin are required
of the phase. -/
theorem exists_phaseJacquetIntegral_ne_zero (μ : Measure (Coords[r])) [μ.IsAddHaarMeasure]
    {ψ : Coords[r] → ℂ} (hψ : Continuous ψ) (hψ₀ : ψ 0 ≠ 0) (k : Fin r → ℤ)
    (s₀ : Fin r → ℂ) :
    ∃ F : (Fin r → ℂ) → Langlands.GeneralLinear r ℂ → ℂ,
      IsKPComplexFlatFamily k F ∧
        (∀ s, Integrable (phaseJacquetIntegrand ψ (F s)) μ) ∧
        Differentiable ℂ (fun s => phaseJacquetIntegral μ ψ (F s)) ∧
        phaseJacquetIntegral μ ψ (F s₀) ≠ 0 := by
  let ε : Fin r → ℝ := fun m =>
    cellRatio m (jacquetPoint (0 : Coords[r]) : Matrix (Fin r) (Fin r) ℂ) / 2
  have hε (m : Fin r) : 0 < ε m := half_pos (cellRatio_jacquetPoint_pos 0 m)
  have hεlt (m : Fin r) : ε m < cellRatio m (jacquetPoint (0 : Coords[r]) : Matrix (Fin r) (Fin r) ℂ) :=
    half_lt_self (cellRatio_jacquetPoint_pos 0 m)
  have ha : phaseWeight ψ k ε s₀ 0 ≠ 0 := by
    simpa only [phaseWeight, jacquetCharacter_zero, div_one] using
      mul_ne_zero hψ₀ (jacquetWeight_zero_ne_zero k s₀ hεlt)
  obtain ⟨δ, hδ, hδW⟩ := Metric.continuousAt_iff.mp
    ((continuous_phaseWeight_right hψ k ε s₀).continuousAt (x := (0 : Coords[r])))
    (‖phaseWeight ψ k ε s₀ 0‖ / 2) (half_pos (norm_pos_iff.mpr ha))
  let f : ContDiffBump (0 : Coords[r]) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have h := phaseJacquetIntegral_openCellSection μ hψ k ε f
  refine ⟨openCellSection k ε f, isKPComplexFlatFamily_openCellSection k hε f.contDiff,
    h.1, h.2, phaseJacquetIntegral_ne_zero_of_near μ hψ k ε s₀ f fun x hx => ?_⟩
  simpa only [dist_eq_norm] using hδW (Metric.mem_ball.mp hx)

end Langlands.KazhdanPatterson.KPComplexOpenCell
