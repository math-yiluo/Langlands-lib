import Langlands.Endoscopy.Weighted.LogGerm

open Filter Topology

namespace Langlands.Endoscopy.Weighted.LogGerm

/-- Pulling back a power-saving error multiplies the bound by `K ^ r`
while preserving the exponent `r` on every admissible domain. -/
theorem errorPullback : ErrorPullbackStatement := by
  intro F _ _ _ _ _ I J _ _ S S' ξ d d' hξ hd hd' hctrl r hr f hf c hc
  obtain ⟨⟨K, hK, hdist⟩, hdom⟩ := hctrl
  obtain ⟨c', hc', hmap⟩ := hdom c hc
  obtain ⟨C, hC, hbound⟩ := hf c' hc'
  refine ⟨C * K ^ r, mul_pos hC (Real.rpow_pos_of_pos hK r), ?_⟩
  have ht : Tendsto ξ (𝓝 1) (𝓝 1) := by simpa only [map_one] using hξ.tendsto 1
  filter_upwards [hdist, hmap, ht.eventually hbound] with a ha hmem hest
  intro h
  calc
    ‖(f ∘ ξ) a‖ ≤ C * d' (ξ a) ^ r := hest (hmem h)
    _ ≤ C * (K * d a) ^ r :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hd'.1 _) ha hr.le) hC.le
    _ = C * K ^ r * d a ^ r := by rw [Real.mul_rpow hK.le (hd.1 a), mul_assoc]

end Langlands.Endoscopy.Weighted.LogGerm
