import Langlands.Analysis.Local.ModularCharacterTriviality
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-! # Haar measure in a group with a closed abelian subgroup of finite index -/

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal

namespace Langlands.ModularCharacter

/-- Every Haar measure is right invariant when the group has a closed abelian subgroup of
finite index. -/
theorem isMulRightInvariant_of_finiteIndex_commutative
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (H : Subgroup G) [H.FiniteIndex] (hH : IsClosed (H : Set G))
    (hcomm : ∀ x ∈ H, ∀ y ∈ H, Commute x y) (μ : Measure G) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by
  have hHo := H.isOpen_of_isClosed_of_finiteIndex hH
  obtain ⟨C, hC, h1, hCH⟩ := exists_compact_subset hHo H.one_mem
  have hCpos : μ C ≠ 0 := (measure_pos_of_nonempty_interior μ ⟨1, h1⟩).ne'
  have hCfin : μ C ≠ ∞ := hC.measure_lt_top.ne
  have hTrivial (g : G) (hg : g ∈ H) : modularCharacter g = 1 := by
    have hpre : (· * g) ⁻¹' C = (g * ·) ⁻¹' C := by
      ext x
      change x * g ∈ C ↔ g * x ∈ C
      constructor
      · intro hx
        have hxH := (H.mul_mem_cancel_right hg).mp (hCH hx)
        rwa [(hcomm g hg x hxH).eq]
      · intro hx
        have hxH := (H.mul_mem_cancel_left hg).mp (hCH hx)
        rwa [(hcomm x hxH g hg).eq]
    have hscale := congrArg (fun m : Measure G => m C) (map_mul_right_eq_smul μ g)
    change μ.map (· * g) C = modularCharacter g • μ C at hscale
    rw [Measure.map_apply (measurable_mul_const g) hC.measurableSet, hpre,
      ← Measure.map_apply (measurable_const_mul g) hC.measurableSet,
      map_mul_left_eq_self, nnreal_smul_coe_apply] at hscale
    exact ENNReal.coe_inj.mp ((ENNReal.mul_eq_right hCpos hCfin).mp hscale.symm)
  refine isMulRightInvariant_of_modularCharacter_eq_one (fun g => ?_) μ
  obtain ⟨n, hn, -, hg⟩ := H.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := H)) g
  have hpow := hTrivial (g ^ n) hg
  rw [map_pow] at hpow
  exact (pow_eq_one_iff_of_nonneg zero_le hn.ne').mp hpow

end Langlands.ModularCharacter
