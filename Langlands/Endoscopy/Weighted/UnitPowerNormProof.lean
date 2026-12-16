import Langlands.Endoscopy.Weighted.LogGerm
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-! # Norms of differences of unit powers near one -/

open Filter Topology Langlands.LocalField

namespace Langlands.Endoscopy.Weighted.LogGerm

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem isOpen_abs_one (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    IsOpen {z : F | residueNormalizedAbsoluteValue F z = 1} := by
  obtain ⟨d, ht, hd, hu⟩ := residueNormalizedMetric F
  have hs : @IsOpen F d.toUniformSpace.toTopologicalSpace
      {z : F | @dist F d.toDist z 0 = 1} :=
    @IsUltrametricDist.isOpen_sphere F d.toPseudoMetricSpace hu 0 1 one_ne_zero
  rw [ht] at hs
  simpa only [hd, sub_zero] using hs

/-- The geometric factor tends to the exponent even where the difference vanishes. -/
private theorem eventually_abs_pow_sub_pow {X : Type*} {l : Filter X} {a b : X → F}
    {m : ℕ} (hm : UnitPower F m) (ha : Tendsto a l (𝓝 1)) (hb : Tendsto b l (𝓝 1)) :
    ∀ᶠ x in l, residueNormalizedAbsoluteValue F (a x ^ m - b x ^ m) =
      residueNormalizedAbsoluteValue F (a x - b x) := by
  have hsum : Tendsto (fun x => ∑ i ∈ Finset.range m, a x ^ i * b x ^ (m - 1 - i)) l
      (𝓝 (∑ _i ∈ Finset.range m, (1 : F))) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    simpa only [one_pow, mul_one] using (ha.pow i).mul (hb.pow (m - 1 - i))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  have hunit : ∀ᶠ z in 𝓝 (m : F), residueNormalizedAbsoluteValue F z = 1 :=
    (isOpen_abs_one F).mem_nhds hm.2
  filter_upwards [hsum.eventually hunit] with x hx
  rw [← geom_sum₂_mul, map_mul, hx, one_mul]

/-- Raising to a residue-unit power preserves both differences in norm near one. -/
theorem unitPowerNorm : UnitPowerNormStatement.{u} := by
  intro F _ _ _ _ _ m hm
  have hx : Tendsto (fun x : Fˣ => (x : F)) (𝓝 1) (𝓝 1) := Units.continuous_val.tendsto 1
  have hi : Tendsto (fun x : Fˣ => (x : F)⁻¹) (𝓝 1) (𝓝 1) := by
    simpa only [inv_one] using hx.inv₀ one_ne_zero
  simpa only [inv_pow, one_pow] using
    (eventually_abs_pow_sub_pow hm hx hi).and (eventually_abs_pow_sub_pow hm hx tendsto_const_nhds)

end Langlands.Endoscopy.Weighted.LogGerm
