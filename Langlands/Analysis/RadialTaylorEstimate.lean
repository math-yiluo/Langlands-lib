import Langlands.Analysis.LocalSobolevPointwise
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# A pointwise estimate from radial derivatives

Averaging one-variable Taylor estimates over rays bounds the value at the
centre of a ball by integrals of majorants for the derivatives on those rays.
-/

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff ENNReal

set_option autoImplicit false

namespace Langlands.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Averaging Taylor's formula from time `1` to time `0` uses the derivatives
at time `1` up to order `n` and one integral at order `n + 1`. The factors
here are those of the one-variable Taylor estimate on the interval `(-2, 2)`. -/
def radialTaylorWeight (n k : ℕ) : ℝ≥0∞ :=
  if k ≤ n then ENNReal.ofReal ((2 : ℝ) ^ k / k.factorial)
  else ENNReal.ofReal ((2 : ℝ) ^ (n + 1) / n.factorial)

theorem radialTaylorWeight_ne_top (n k : ℕ) : radialTaylorWeight n k ≠ ⊤ := by
  unfold radialTaylorWeight
  split <;> exact ENNReal.ofReal_ne_top

/-- If the `k`-th derivative of `t ↦ u (t • y)` is bounded by `M k (t • y)`,
the value at the centre is bounded by the integrals of the `M k` on the ball.
The dilation factor in the remainder is compensated by taking `n` at least
the dimension of the space. -/
theorem measure_ball_mul_enorm_le_radialTaylor {u : E → F} {r : ℝ} {n : ℕ}
    (hn : Module.finrank ℝ E ≤ n) (M : ℕ → E → ℝ≥0∞) (hM : ∀ k, Measurable (M k))
    (hu : ∀ y ∈ ball (0 : E) r, ContDiff ℝ ∞ (fun t : ℝ => u (t • y)))
    (hder : ∀ (k : ℕ) y, y ∈ ball (0 : E) r → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedDeriv k (fun s : ℝ => u (s • y)) t‖ₑ ≤ M k (t • y)) :
    μ (ball (0 : E) r) * ‖u 0‖ₑ ≤
      ∑ k ∈ Finset.range (n + 2), radialTaylorWeight n k * ∫⁻ y in ball 0 r, M k y ∂μ := by
  let B := ball (0 : E) r
  let a := radialTaylorWeight n
  let h := M (n + 1)
  let T := Ioo (0 : ℝ) 1
  have ha (k : ℕ) : a k ≠ ⊤ := radialTaylorWeight_ne_top n k
  have hb (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      a k = ENNReal.ofReal ((2 : ℝ) ^ k / k.factorial) := by
    simp [a, radialTaylorWeight, Nat.le_of_lt_succ (Finset.mem_range.mp hk)]
  have hlast : a (n + 1) = ENNReal.ofReal ((2 : ℝ) ^ (n + 1) / n.factorial) := by
    simp [a, radialTaylorWeight]
  let Remainder (y : E) (t : ℝ) :=
    ENNReal.ofReal ((1 - t) ^ n) * h ((1 - t) • y)
  have hpt (y : E) (hy : y ∈ B) :
      ‖u 0‖ₑ ≤ (∑ k ∈ Finset.range (n + 1), a k * M k y) +
        a (n + 1) * ∫⁻ t in T, Remainder y t := by
    let v : ℝ → F := fun t => u (t • y)
    have hv (k : ℕ) (t : ℝ) :
        ‖iteratedFDeriv ℝ k v t‖ₑ = ‖iteratedDeriv k v t‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hseg (t : ℝ) : 1 + t • ((0 : ℝ) - 1) = 1 - t := by
      simp [smul_eq_mul, sub_eq_add_neg]
    have hTaylor := enorm_le_sum_add_lintegral_of_mem_ball
      (x := (0 : ℝ)) (y := 1) (ρ := 2) (hu y hy).contDiffOn
      (by norm_num [mem_ball, Real.dist_eq]) n
    simp only [v, hv, hseg, zero_smul] at hTaylor
    refine hTaylor.trans (add_le_add (Finset.sum_le_sum fun k hk => ?_) ?_)
    · rw [hb k hk]
      exact mul_le_mul_right (by simpa only [one_smul] using hder k y hy 1 (by simp)) _
    · rw [hlast]
      refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun t ht => ?_) _
      exact mul_le_mul_right (hder (n + 1) y hy (1 - t)
        ⟨sub_nonneg.mpr ht.2.le, sub_le_self _ ht.1.le⟩) _
  have hinner (t : ℝ) (ht : t ∈ T) :
      ∫⁻ y in B, Remainder y t ∂μ ≤ ∫⁻ y in B, h y ∂μ := by
    have hc₀ : 0 < 1 - t := sub_pos.mpr ht.2
    have hc₁ : 1 - t ≤ 1 := sub_le_self _ ht.1.le
    dsimp only [Remainder]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hc₀.le hc₁ hn))
      _).trans ?_
    simpa only [sub_zero, zero_add] using
      ofReal_pow_finrank_mul_setLIntegral_ball_homothety_le μ h (0 : E) r hc₀ hc₁
  have hterm (k : ℕ) : AEMeasurable (fun y => a k * M k y) (μ.restrict B) :=
    ((hM k).const_mul _).aemeasurable
  have hsum : AEMeasurable (fun y => ∑ k ∈ Finset.range (n + 1), a k * M k y)
      (μ.restrict B) :=
    Finset.aemeasurable_fun_sum _ fun k _ => hterm k
  have hprod : AEMeasurable (uncurry Remainder) ((μ.restrict B).prod (volume.restrict T)) := by
    apply Measurable.aemeasurable
    change Measurable fun p : E × ℝ => ENNReal.ofReal ((1 - p.2) ^ n) * h ((1 - p.2) • p.1)
    exact (by fun_prop : Measurable fun p : E × ℝ => ENNReal.ofReal ((1 - p.2) ^ n)).mul
      ((hM _).comp (by fun_prop))
  calc
    μ B * ‖u 0‖ₑ = ∫⁻ _ in B, ‖u 0‖ₑ ∂μ := by rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ y in B, ((∑ k ∈ Finset.range (n + 1), a k * M k y) +
        a (n + 1) * ∫⁻ t in T, Remainder y t) ∂μ :=
      setLIntegral_mono' measurableSet_ball hpt
    _ = (∑ k ∈ Finset.range (n + 1), a k * ∫⁻ y in B, M k y ∂μ) +
        a (n + 1) * ∫⁻ t in T, ∫⁻ y in B, Remainder y t ∂μ := by
      rw [lintegral_add_left' hsum, lintegral_finsetSum' _ (fun k _ => hterm k),
        lintegral_const_mul' _ _ (ha _), lintegral_lintegral_swap hprod]
      congr 1
      exact Finset.sum_congr rfl fun k _ => lintegral_const_mul' _ _ (ha k)
    _ ≤ (∑ k ∈ Finset.range (n + 1), a k * ∫⁻ y in B, M k y ∂μ) +
        a (n + 1) * ∫⁻ _ in T, ∫⁻ y in B, h y ∂μ :=
      add_le_add le_rfl (mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo hinner) _)
    _ = _ := by
      rw [setLIntegral_const, show volume T = 1 by simp [T, Real.volume_Ioo], mul_one]
      conv_rhs => rw [Finset.sum_range_succ]

end Langlands.Analysis
