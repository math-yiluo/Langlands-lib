import Langlands.Stabilization.Global.OrbitSums

/-! # Vanishing by maximality in the product order -/

namespace Langlands.Stabilization.Global

open scoped ComplexOrder

universe u v w x y

/-- The leading orbit equations detect all nonnegative coefficients on the fibres. -/
theorem leadingOrbitSums : LeadingOrbitSumsStatement.{u, v, w, x, y} := by
  classical
  intro X I T V _ R _ B fibre c terms source weight n γ hc hs hd hn he j hj a ha
  by_contra hne
  let C (i : I) := ∑ b ∈ fibre i, c b
  have hC (i) (hi : i ∈ B) : 0 ≤ C i := Finset.sum_nonneg (hc i hi)
  have hpos : 0 < C j := Finset.sum_pos' (hc j hj) ⟨a, ha, (hc j hj a ha).lt_of_ne (Ne.symm hne)⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_maximalFor weight (B.filter fun k => 0 < C k)
    ⟨j, Finset.mem_filter.mpr ⟨hj, hpos⟩⟩
  obtain ⟨hi, hCi⟩ := Finset.mem_filter.mp hi
  -- At a maximal active weight each contributing source has the same weight at every place.
  have positive (t) (ht : t ∈ terms i) (hct : 0 < C (source t)) (htn : ∀ v, n t v ≠ 0) :
      0 < (C (source t) : ℂ) * (∏ v, n t v) * γ t := by
    have hle : weight i ≤ weight (source t) := fun v => (hn i hi t ht v (htn v)).1
    have hge := hmax (Finset.mem_filter.mpr ⟨(hs i hi t ht).1, hct⟩) hle
    refine mul_pos (mul_pos (Complex.zero_lt_real.mpr hct) (Finset.prod_pos ?_))
      (Complex.zero_lt_real.mpr (hs i hi t ht).2)
    exact fun v _ => (hn i hi t ht v (htn v)).2 (le_antisymm (hle v) (hge v))
  apply (ne_of_gt (b := 0) ?_) (he i hi)
  change 0 < ∑ t ∈ terms i, (C (source t) : ℂ) * (∏ v, n t v) * γ t
  apply Finset.sum_pos'
  · intro t ht
    rcases (hC _ (hs i hi t ht).1).eq_or_lt with hzero | hct
    · simp [← hzero]
    by_cases hnz : ∀ v, n t v ≠ 0
    · exact (positive t ht hct hnz).le
    push Not at hnz
    obtain ⟨v,hv⟩ := hnz
    rw [Finset.prod_eq_zero (Finset.mem_univ v) hv, mul_zero, zero_mul]
  · obtain ⟨t,ht,hsrc,hnz⟩ := hd i hi
    exact ⟨t,ht,positive t ht (hsrc.symm ▸ hCi) hnz⟩

end Langlands.Stabilization.Global
