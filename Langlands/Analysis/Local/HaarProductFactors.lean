import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Prod

/-! # Haar measures on the factors of a product Haar measure -/

open MeasureTheory MeasureTheory.Measure Set Topology

set_option autoImplicit false

namespace Langlands.QuotientIntegration

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [MeasurableSpace G] [MeasurableSpace H]

/-- If a product measure is Haar, both of its factors are Haar. -/
abbrev HaarProductFactorsStatement
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    [LocallyCompactSpace G] [LocallyCompactSpace H] [SecondCountableTopology H]
    [BorelSpace G] [BorelSpace H] (μ : Measure G) (ν : Measure H) : Prop :=
  (μ.prod ν).IsHaarMeasure → μ.IsHaarMeasure ∧ ν.IsHaarMeasure

variable [IsTopologicalGroup G] [IsTopologicalGroup H]
  [LocallyCompactSpace G] [LocallyCompactSpace H] [SecondCountableTopology H]
  [BorelSpace G] [BorelSpace H]

theorem haarProductFactors (μ : Measure G) (ν : Measure H) : HaarProductFactorsStatement μ ν := by
  intro hprod
  let : (μ.prod ν).IsHaarMeasure := hprod
  let : SFinite ν := by
    by_contra h
    exact (NeZero.ne (μ.prod ν)) (by simp [Measure.prod, h])
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨L, hL, hLn⟩ := exists_compact_mem_nhds (1 : H)
  have hKne : (interior K).Nonempty := ⟨1, mem_interior_iff_mem_nhds.mpr hKn⟩
  have hLne : (interior L).Nonempty := ⟨1, mem_interior_iff_mem_nhds.mpr hLn⟩
  have hpos : 0 < μ K * ν L := by
    rw [← Measure.prod_prod]
    exact lt_of_lt_of_le ((isOpen_interior.prod isOpen_interior).measure_pos (μ.prod ν)
      (hKne.prod hLne)) (measure_mono (Set.prod_mono interior_subset interior_subset))
  have hμK : μ K ≠ 0 := fun h => hpos.ne' (by simp [h])
  have hνL : ν L ≠ 0 := fun h => hpos.ne' (by simp [h])
  have hμfin : IsFiniteMeasureOnCompacts μ := by
    refine ⟨fun {S} hS => ?_⟩
    have hfin := (hS.prod hL).measure_lt_top (μ := μ.prod ν)
    rw [Measure.prod_prod] at hfin
    exact lt_top_iff_ne_top.mpr (fun h => by simp [h, hνL] at hfin)
  have hνfin : IsFiniteMeasureOnCompacts ν := by
    refine ⟨fun {S} hS => ?_⟩
    have hfin := (hK.prod hS).measure_lt_top (μ := μ.prod ν)
    rw [Measure.prod_prod] at hfin
    exact lt_top_iff_ne_top.mpr (fun h => by simp [h, hμK] at hfin)
  let : IsFiniteMeasureOnCompacts μ := hμfin
  let : IsFiniteMeasureOnCompacts ν := hνfin
  constructor
  · refine { toIsFiniteMeasureOnCompacts := hμfin, map_mul_left_eq_self := ?_, open_pos := ?_ }
    · intro g
      ext S hS
      rw [Measure.map_apply (measurable_const_mul g) hS]
      apply (ENNReal.mul_left_inj hνL hL.measure_lt_top.ne).mp
      have h := measure_preimage_mul (μ.prod ν) (g, (1 : H)) (S ×ˢ L)
      have hpre :
          (fun x : G × H => (g, (1 : H)) * x) ⁻¹' (S ×ˢ L) =
            ((fun x => g * x) ⁻¹' S) ×ˢ L := by
        ext x
        simp
      rw [hpre, Measure.prod_prod, Measure.prod_prod] at h
      exact h
    · intro U hU hUne hz
      have h := (hU.prod isOpen_interior).measure_ne_zero (μ.prod ν) (hUne.prod hLne)
      exact h (by simp [Measure.prod_prod, hz])
  · refine { toIsFiniteMeasureOnCompacts := hνfin, map_mul_left_eq_self := ?_, open_pos := ?_ }
    · intro g
      ext S hS
      rw [Measure.map_apply (measurable_const_mul g) hS]
      apply (ENNReal.mul_right_inj hμK hK.measure_lt_top.ne).mp
      have h := measure_preimage_mul (μ.prod ν) ((1 : G), g) (K ×ˢ S)
      have hpre :
          (fun x : G × H => ((1 : G), g) * x) ⁻¹' (K ×ˢ S) =
            K ×ˢ ((fun x => g * x) ⁻¹' S) := by
        ext x
        simp
      rw [hpre, Measure.prod_prod, Measure.prod_prod] at h
      exact h
    · intro U hU hUne hz
      have h := (isOpen_interior.prod hU).measure_ne_zero (μ.prod ν) (hKne.prod hUne)
      exact h (by simp [Measure.prod_prod, hz])

end Langlands.QuotientIntegration
