import Langlands.Representation.Archimedean.ComplexDominanceLimit

/-! # Comparison of leading block coefficients at equal real exponents -/

noncomputable section

open Filter Topology

namespace Langlands.Archimedean.ComplexDominance

open ComplexBlockJacquet ComplexBlockLimit ComplexBlockLimitSum ComplexBlockParabolic ComplexDuality
  ComplexJacquetLimit ComplexPartialJacquet
open ComplexReverseBlockRecursion (coeff)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {a k : ℕ} {χ ψ : ℕ → ℂˣ → ℂ} {e d : ℕ → ℂ}

/-- In the same tied block decomposition, the leading coefficients of two inducing families
with matching real exponents satisfy the coefficient identity up to a common unit scalar.
The scalar is independent of the test functions. -/
theorem exists_blockTerm_eq_mul_sum (hT1 : ComplexBlockChartIntegrableStatement)
    (hT3 : ComplexBlockParabolicIntegrationStatement)
    (hχ : IsPhasePower χ e) (hψ : IsPhasePower ψ d)
    (he : IsBlockDominant e a k) (hd : IsBlockDominant d a k)
    (hEq : ∀ l < a + (k + 1), (e l).re = (d l).re) :
    ∃ z : ℂ, z ≠ 0 ∧
      ∀ {ι : Type} [Fintype ι]
        {u y : Langlands.GeneralLinear (a + (k + 1)) ℂ → ℂ}
        {α β : ι → Langlands.GeneralLinear (a + (k + 1)) ℂ → ℂ},
        u ∈ principalSeries ℂ (a + (k + 1)) (dualChar χ) →
        y ∈ principalSeries ℂ (a + (k + 1)) χ →
        (∀ i, α i ∈ principalSeries ℂ (a + (k + 1)) (dualChar ψ)) →
        (∀ i, β i ∈ principalSeries ℂ (a + (k + 1)) ψ) →
        (∀ (s : ℝ) (hs : 0 < s),
          coeff u y (dTail (a := a) (k := k + 1) (positiveUnit s hs)) =
            ∑ i, coeff (α i) (β i) (dTail (a := a) (k := k + 1) (positiveUnit s hs))) →
        blockTerm (a := a) (k := k) u y =
          z * ∑ i, blockTerm (a := a) (k := k) (α i) (β i) := by
  have hpower : tailPower a k d = tailPower a k e := by
    unfold tailPower
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [normExponent, Complex.neg_re, hEq (a + j) (Nat.add_lt_add_left j.isLt a)]
  let s (m : ℕ) : ℝ := (m : ℝ) + 1
  have hs (m : ℕ) : 0 < s m := by dsimp [s]; positivity
  let ratio (m : ℕ) : ℂ :=
    tailScalar a k ψ (positiveUnit (s m) (hs m)) /
      tailScalar a k χ (positiveUnit (s m) (hs m))
  have htail (m : ℕ) : tailScalar a k χ (positiveUnit (s m) (hs m)) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_tailScalar hχ]
    exact (Real.rpow_pos_of_pos (hs m) _).ne'
  have hcircle (m : ℕ) : ratio m ∈ Metric.sphere (0 : ℂ) 1 := by
    dsimp only [ratio]
    rw [Metric.mem_sphere, dist_zero_right, norm_div, norm_tailScalar hψ,
      norm_tailScalar hχ, hpower, div_self (Real.rpow_pos_of_pos (hs m) _).ne']
  obtain ⟨z, hz, φ, hφ, hratio⟩ :=
    (isCompact_sphere (0 : ℂ) 1).tendsto_subseq hcircle
  have hz0 : z ≠ 0 := by
    have hnorm : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    intro h
    simp [h] at hnorm
  refine ⟨z, hz0, ?_⟩
  intro ι _ u y α β hu hy hα hβ hcoeff
  obtain ⟨c, hc, hfactor⟩ := exists_coefficient_factor (a := a) (k := k) hT3
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hnormalized (m : ℕ) :
      tripleΦ (a := a) (k := k) u y (s m) =
        ratio m * ∑ i, tripleΦ (a := a) (k := k) (α i) (β i) (s m) := by
    have h := hcoeff (s m) (hs m)
    rw [hfactor hχ hu hy, Finset.sum_congr rfl (fun i _ => hfactor hψ (hα i) (hβ i) (hs m)),
      ← Finset.mul_sum, ← Finset.mul_sum] at h
    dsimp only [ratio]
    rw [div_mul_eq_mul_div, eq_div_iff (htail m), mul_comm _ (tailScalar a k χ _)]
    exact mul_left_cancel₀ hc0 h
  have hφt := hφ.tendsto_atTop
  have hleft := (tendsto_tripleΦ (a := a) (k := k) hT1 hχ he.tie he.ord he.gap hu hy).comp hφt
  have hright := hratio.mul ((tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_tripleΦ (a := a) (k := k) hT1 hψ hd.tie hd.ord hd.gap (hα i) (hβ i)).comp hφt)
  change Tendsto (fun m => ratio (φ m) *
    ∑ i, tripleΦ (a := a) (k := k) (α i) (β i) (s (φ m))) atTop
    (𝓝 (z * ∑ i, blockTerm (a := a) (k := k) (α i) (β i))) at hright
  have hseq := funext fun m => hnormalized (φ m)
  rw [← hseq] at hright
  exact tendsto_nhds_unique hleft hright

end Langlands.Archimedean.ComplexDominance
