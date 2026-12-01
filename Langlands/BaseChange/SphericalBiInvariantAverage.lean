import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Spherical
import Mathlib.MeasureTheory.Group.LIntegral

/-! # Integrals of a spherical function over a bi-invariant set -/

noncomputable section

open MeasureTheory Measure
open scoped ENNReal

namespace Langlands.BaseChange

open HarishChandraSchwartz

universe u

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
  [BorelSpace H] (μ : Measure H)

/-- Left translation by `k` does not change an integral over a set `C` with `k C = C`, for a left
invariant measure. -/
theorem setLIntegral_mul_left_eq_of_forall_mem_iff [μ.IsMulLeftInvariant] {C : Set H}
    (hC : MeasurableSet C) {k : H} (hk : ∀ y, k * y ∈ C ↔ y ∈ C) (f : H → ℝ≥0∞) :
    ∫⁻ y in C, f (k * y) ∂μ = ∫⁻ y in C, f y ∂μ := by
  rw [← lintegral_indicator hC, ← lintegral_indicator hC,
    ← lintegral_mul_left_eq_self (μ := μ) (C.indicator f) k]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ C
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((hk y).mpr hy)]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem fun h => hy ((hk y).mp h)]

/-- Right translation by `k` does not change an integral over a set `C` with `C k = C`, for a right
invariant measure. -/
theorem setLIntegral_mul_right_eq_of_forall_mem_iff [μ.IsMulRightInvariant] {C : Set H}
    (hC : MeasurableSet C) {k : H} (hk : ∀ y, y * k ∈ C ↔ y ∈ C) (f : H → ℝ≥0∞) :
    ∫⁻ y in C, f (y * k) ∂μ = ∫⁻ y in C, f y ∂μ := by
  rw [← lintegral_indicator hC, ← lintegral_indicator hC,
    ← lintegral_mul_right_eq_self (μ := μ) (C.indicator f) k]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ C
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((hk y).mpr hy)]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem fun h => hy ((hk y).mp h)]

variable [SecondCountableTopology H] [SFinite μ] {K : Subgroup H} [CompactSpace K]
  {Ξ : H → ℝ}

/-- For a nonnegative continuous `Ξ` satisfying the functional equation
`∫_K Ξ(a k b) dk = Ξ(a) Ξ(b)`, and a set `C` with `K C = C`,
`∫_C Ξ(a y b) dy = Ξ(a) ∫_C Ξ(y b) dy`. -/
theorem setLIntegral_ofReal_mul_mul_eq_left [μ.IsMulLeftInvariant] (hΞc : Continuous Ξ)
    (hΞ0 : ∀ g, 0 ≤ Ξ g)
    (hsph : ∀ a b, ∫ k : K, Ξ (a * k * b) ∂normalizedHaar K = Ξ a * Ξ b)
    {C : Set H} (hC : MeasurableSet C) (hCl : ∀ k ∈ K, ∀ y, k * y ∈ C ↔ y ∈ C) (a b : H) :
    ∫⁻ y in C, ENNReal.ofReal (Ξ (a * y * b)) ∂μ =
      ENNReal.ofReal (Ξ a) * ∫⁻ y in C, ENNReal.ofReal (Ξ (y * b)) ∂μ := by
  have hK : ∀ z : H, ∫⁻ k : K, ENNReal.ofReal (Ξ (a * k * z)) ∂normalizedHaar K =
      ENNReal.ofReal (Ξ a * Ξ z) := by
    intro z
    rw [← hsph, ofReal_integral_eq_lintegral_ofReal]
    · exact (hΞc.comp ((continuous_const.mul continuous_subtype_val).mul
        continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact Filter.Eventually.of_forall fun k => hΞ0 _
  have hmeas : AEMeasurable (Function.uncurry fun (k : K) (y : H) =>
      ENNReal.ofReal (Ξ (a * k * (y * b)))) ((normalizedHaar K).prod (μ.restrict C)) :=
    (ENNReal.continuous_ofReal.comp (hΞc.comp ((continuous_const.mul
      (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_snd.mul continuous_const)))).measurable.aemeasurable
  calc ∫⁻ y in C, ENNReal.ofReal (Ξ (a * y * b)) ∂μ
      = ∫⁻ _k : K, ∫⁻ y in C, ENNReal.ofReal (Ξ (a * y * b)) ∂μ ∂normalizedHaar K := by
        rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ k : K, ∫⁻ y in C, ENNReal.ofReal (Ξ (a * k * (y * b))) ∂μ ∂normalizedHaar K := by
        refine lintegral_congr fun k => ?_
        rw [← setLIntegral_mul_left_eq_of_forall_mem_iff μ hC (hCl k k.2)
          (fun y => ENNReal.ofReal (Ξ (a * y * b)))]
        simp only [mul_assoc]
    _ = ∫⁻ y in C, ∫⁻ k : K, ENNReal.ofReal (Ξ (a * k * (y * b))) ∂normalizedHaar K ∂μ :=
        lintegral_lintegral_swap hmeas
    _ = ∫⁻ y in C, ENNReal.ofReal (Ξ a) * ENNReal.ofReal (Ξ (y * b)) ∂μ := by
        refine lintegral_congr fun y => ?_
        rw [hK, ENNReal.ofReal_mul (hΞ0 a)]
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- For a nonnegative continuous `Ξ` satisfying the functional equation
`∫_K Ξ(a k b) dk = Ξ(a) Ξ(b)`, and a set `C` with `C K = C`,
`∫_C Ξ(y b) dy = Ξ(b) ∫_C Ξ(y) dy`. -/
theorem setLIntegral_ofReal_mul_eq_right [μ.IsMulRightInvariant] (hΞc : Continuous Ξ)
    (hΞ0 : ∀ g, 0 ≤ Ξ g)
    (hsph : ∀ a b, ∫ k : K, Ξ (a * k * b) ∂normalizedHaar K = Ξ a * Ξ b)
    {C : Set H} (hC : MeasurableSet C) (hCr : ∀ k ∈ K, ∀ y, y * k ∈ C ↔ y ∈ C) (b : H) :
    ∫⁻ y in C, ENNReal.ofReal (Ξ (y * b)) ∂μ =
      ENNReal.ofReal (Ξ b) * ∫⁻ y in C, ENNReal.ofReal (Ξ y) ∂μ := by
  have hK : ∀ z : H, ∫⁻ k : K, ENNReal.ofReal (Ξ (z * k * b)) ∂normalizedHaar K =
      ENNReal.ofReal (Ξ z * Ξ b) := by
    intro z
    rw [← hsph, ofReal_integral_eq_lintegral_ofReal]
    · exact (hΞc.comp ((continuous_const.mul continuous_subtype_val).mul
        continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact Filter.Eventually.of_forall fun k => hΞ0 _
  have hmeas : AEMeasurable (Function.uncurry fun (k : K) (y : H) =>
      ENNReal.ofReal (Ξ (y * k * b))) ((normalizedHaar K).prod (μ.restrict C)) :=
    (ENNReal.continuous_ofReal.comp (hΞc.comp ((continuous_snd.mul
      (continuous_subtype_val.comp continuous_fst)).mul continuous_const))).measurable.aemeasurable
  calc ∫⁻ y in C, ENNReal.ofReal (Ξ (y * b)) ∂μ
      = ∫⁻ _k : K, ∫⁻ y in C, ENNReal.ofReal (Ξ (y * b)) ∂μ ∂normalizedHaar K := by
        rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ k : K, ∫⁻ y in C, ENNReal.ofReal (Ξ (y * k * b)) ∂μ ∂normalizedHaar K := by
        refine lintegral_congr fun k => ?_
        rw [← setLIntegral_mul_right_eq_of_forall_mem_iff μ hC (hCr k k.2)
          (fun y => ENNReal.ofReal (Ξ (y * b)))]
    _ = ∫⁻ y in C, ∫⁻ k : K, ENNReal.ofReal (Ξ (y * k * b)) ∂normalizedHaar K ∂μ :=
        lintegral_lintegral_swap hmeas
    _ = ∫⁻ y in C, ENNReal.ofReal (Ξ b) * ENNReal.ofReal (Ξ y) ∂μ := by
        refine lintegral_congr fun y => ?_
        rw [hK, ENNReal.ofReal_mul (hΞ0 y), mul_comm]
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **Averaging a spherical function over a bi-invariant set.** For a nonnegative continuous
`Ξ` satisfying `∫_K Ξ(a k b) dk = Ξ(a) Ξ(b)` (Waldspurger's Lemma II.1.3 for Harish-Chandra's
`Ξ`), a measure invariant on both sides, and a measurable set `C` with `K C = C = C K`,
`∫_C Ξ(a y b) dy = Ξ(a) Ξ(b) ∫_C Ξ(y) dy`. -/
theorem setLIntegral_ofReal_mul_mul_eq [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    (hΞc : Continuous Ξ) (hΞ0 : ∀ g, 0 ≤ Ξ g)
    (hsph : ∀ a b, ∫ k : K, Ξ (a * k * b) ∂normalizedHaar K = Ξ a * Ξ b)
    {C : Set H} (hC : MeasurableSet C) (hCl : ∀ k ∈ K, ∀ y, k * y ∈ C ↔ y ∈ C)
    (hCr : ∀ k ∈ K, ∀ y, y * k ∈ C ↔ y ∈ C) (a b : H) :
    ∫⁻ y in C, ENNReal.ofReal (Ξ (a * y * b)) ∂μ =
      ENNReal.ofReal (Ξ a * Ξ b) * ∫⁻ y in C, ENNReal.ofReal (Ξ y) ∂μ := by
  rw [setLIntegral_ofReal_mul_mul_eq_left μ hΞc hΞ0 hsph hC hCl a b,
    setLIntegral_ofReal_mul_eq_right μ hΞc hΞ0 hsph hC hCr b, ENNReal.ofReal_mul (hΞ0 a),
    mul_assoc]

end Langlands.BaseChange
