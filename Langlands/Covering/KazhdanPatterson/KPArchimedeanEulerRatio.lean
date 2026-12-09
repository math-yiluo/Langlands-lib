import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-! # Archimedean Euler ratios at a simple-root divisor -/

namespace Langlands.KazhdanPatterson

open Filter Set
open scoped Topology

set_option autoImplicit false

/-- The real Gamma ratio divided by the positive tail parameter tends to `n / 2`.
    The corresponding complex Gamma ratio divided by that parameter is `n / (2 * π)`. -/
def KPArchimedeanEulerRatioStatement : Prop :=
  ∀ (n : ℕ), 0 < n →
    (Tendsto (fun u : ℝ => Complex.Gammaℝ ((n : ℂ) * (u : ℂ) + 1) /
      Complex.Gammaℝ ((n : ℂ) * (u : ℂ)) / (u : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 ((n : ℂ) / 2))) ∧
    ∀ {u : ℝ}, 0 < u →
      Complex.Gammaℂ ((n : ℂ) * (u : ℂ) + 1) /
        Complex.Gammaℂ ((n : ℂ) * (u : ℂ)) / (u : ℂ) = (n : ℂ) / (2 * Real.pi)

theorem kpArchimedeanEulerRatio : KPArchimedeanEulerRatioStatement := by
  intro n hn
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let z : ℝ → ℂ := fun u => (n : ℂ) * (u : ℂ)
  have hz : Continuous z := continuous_const.mul Complex.continuous_ofReal
  have hzpos {u : ℝ} (hu : 0 < u) : 0 < (z u).re := by
    simpa [z, Complex.mul_re] using mul_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < n) hu
  constructor
  · have hGammaTwo : Complex.Gammaℝ 2 = 1 / Real.pi := by
      simpa [one_add_one_eq_two] using Complex.Gammaℝ_mul_Gammaℝ_add_one 1
    let r : ℝ → ℂ := fun u => ((n : ℂ) / (2 * Real.pi)) *
      ((Complex.Gammaℝ (z u + 2))⁻¹ / (Complex.Gammaℝ (z u + 1))⁻¹)
    have hcont : ContinuousAt r 0 := by
      refine continuousAt_const.mul (ContinuousAt.div ?_ ?_ ?_)
      · exact Complex.differentiable_Gammaℝ_inv.continuous.continuousAt.comp
          (hz.continuousAt.add continuousAt_const)
      · exact Complex.differentiable_Gammaℝ_inv.continuous.continuousAt.comp
          (hz.continuousAt.add continuousAt_const)
      · simp [z]
    have hzero : r 0 = (n : ℂ) / 2 := by
      simp [r, z, hGammaTwo]
      field_simp [hpi]
    refine Tendsto.congr' ?_ (hzero ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with u hu
    have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hu)
    have hzne : z u ≠ 0 := fun h => by simpa [h] using hzpos hu
    have hGamma : Complex.Gammaℝ (z u) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (hzpos hu)
    change r u = Complex.Gammaℝ (z u + 1) / Complex.Gammaℝ (z u) / (u : ℂ)
    simp only [r, div_inv_eq_mul, Complex.Gammaℝ_add_two hzne]
    field_simp [hpi, hu', hGamma, hzne]
    simp [z, mul_assoc, mul_comm]
  · intro u hu
    have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hu)
    have hzne : z u ≠ 0 := fun h => by simpa [h] using hzpos hu
    have hGamma : Complex.Gammaℂ (z u) ≠ 0 := by
      rw [Complex.Gammaℂ_def]
      exact mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero two_ne_zero hpi))))
        (Complex.Gamma_ne_zero_of_re_pos (hzpos hu))
    change Complex.Gammaℂ (z u + 1) / Complex.Gammaℂ (z u) / (u : ℂ) = _
    rw [Complex.Gammaℂ_add_one hzne]
    field_simp [hpi, hu', hGamma]
    simp [z, mul_comm]

end Langlands.KazhdanPatterson
