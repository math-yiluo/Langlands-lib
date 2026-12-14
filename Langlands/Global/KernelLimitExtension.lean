import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Basic

/-! # Extending limits of weighted integrals from compact tests -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Set Topology

namespace Langlands.Global.WeilSiegel

variable {Z ι : Type*} [TopologicalSpace Z] [MeasurableSpace Z]

/-- Outside a compact set the test is arbitrarily small relative to `g`. -/
def HasSmallTail (f : Z → ℂ) (g : Z → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set Z, IsCompact K ∧ ∀ z ∉ K, ‖f z‖ ≤ ε * g z

omit [MeasurableSpace Z] in
theorem HasSmallTail.cutoff [RegularSpace Z] [LocallyCompactSpace Z]
    {f : Z → ℂ} {g : Z → ℝ} (ht : HasSmallTail f g) (hf : Continuous f) (hg : ∀ z, 0 ≤ g z)
    {ε : ℝ} (hε : 0 < ε) : ∃ h : Z → ℂ, Continuous h ∧ HasCompactSupport h ∧
      ∀ z, ‖f z - h z‖ ≤ ε * g z := by
  obtain ⟨K, hK, h⟩ := ht ε hε
  obtain ⟨u, hu, _, huc, hu'⟩ := exists_continuous_one_zero_of_isCompact hK
    isClosed_empty (disjoint_empty _)
  refine ⟨fun z => (u z : ℂ) * f z, (Complex.continuous_ofReal.comp u.continuous).mul hf,
    (huc.comp_left Complex.ofReal_zero).mul_right, fun z => ?_⟩
  by_cases hz : z ∈ K
  · have he : u z = 1 := hu hz
    simpa [he] using mul_nonneg hε.le (hg z)
  · rw [← one_sub_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hu' z).2)]
    exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hu' z).1)) (h z hz)

/-- A convergent family of integrable upper bounds for `g * ‖wᵢ‖`
allows the limit formula to pass to tests with small tails relative to `g`. -/
theorem integral_eq_of_kernel_limit [RegularSpace Z] [LocallyCompactSpace Z]
    (μ ξ : Measure Z) {l : Filter ι} [l.NeBot] (w : ι → Z → ℂ) (m : ℂ)
    (hc : ∀ h : Z → ℂ, Continuous h → HasCompactSupport h → Integrable h ξ ∧
      (∀ i, Integrable (fun z => h z * w i z) μ) ∧
      Tendsto (fun i => m * ∫ z, h z * w i z ∂μ) l (𝓝 (∫ z, h z ∂ξ)))
    (f : Z → ℂ) (hf : Continuous f) (hi : Integrable f ξ)
    (hj : ∀ i, Integrable (fun z => f z * w i z) μ)
    (v : ℂ) (hv : Tendsto (fun i => ∫ z, f z * w i z ∂μ) l (𝓝 v))
    (g : Z → ℝ) (hg : ∀ z, 0 ≤ g z) (hgξ : Integrable g ξ) (ht : HasSmallTail f g)
    (A : ι → Z → ℝ) (hA : ∀ i, Integrable (A i) μ)
    (hdom : ∀ i z, g z * ‖w i z‖ ≤ A i z)
    {M : ℝ} (hM : Tendsto (fun i => ∫ z, A i z ∂μ) l (𝓝 M)) :
    (∫ z, f z ∂ξ) = m * v := by
  have hbound (ε : ℝ) (hε : 0 < ε) :
      ‖(∫ z, f z ∂ξ) - m * v‖ ≤ ε * (∫ z, g z ∂ξ) + ‖m‖ * (ε * M) := by
    obtain ⟨h, hh, hhs, he⟩ := ht.cutoff hf hg hε
    obtain ⟨hi', hj', hv'⟩ := hc h hh hhs
    refine (norm_sub_le_norm_sub_add_norm_sub _ (∫ z, h z ∂ξ) _).trans (add_le_add ?_ ?_)
    · rw [← integral_sub hi hi', ← integral_const_mul]
      exact norm_integral_le_of_norm_le (hgξ.const_mul ε) (ae_of_all _ he)
    · apply le_of_tendsto_of_tendsto' (hv'.sub (hv.const_mul m)).norm
        ((hM.const_mul ε).const_mul ‖m‖)
      intro i
      rw [← mul_sub, norm_mul, ← integral_sub (hj' i) (hj i), ← integral_const_mul ε]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply norm_integral_le_of_norm_le ((hA i).const_mul ε)
      exact ae_of_all _ fun z => by
        rw [← sub_mul, norm_mul, norm_sub_rev]
        exact (mul_le_mul_of_nonneg_right (he z) (norm_nonneg _)).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hdom i z) hε.le)
  have he : Tendsto (fun ε : ℝ => ε * (∫ z, g z ∂ξ) + ‖m‖ * (ε * M)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun ε : ℝ => ε * (∫ z, g z ∂ξ) + ‖m‖ * (ε * M) := by fun_prop
    simpa only [zero_mul, mul_zero, add_zero] using
      (hcont.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto he
    (eventually_mem_nhdsWithin.mono fun ε hε => hbound ε hε)))

end Langlands.Global.WeilSiegel
