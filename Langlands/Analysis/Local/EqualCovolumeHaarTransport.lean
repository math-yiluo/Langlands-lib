import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Global.AdelicWeilNormOneQuotient

/-! # Haar transport with equal finite covolumes -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace Langlands.QuotientIntegration

variable {G G' : Type*} [Group G] [Group G'] [TopologicalSpace G] [TopologicalSpace G']
  [IsTopologicalGroup G] [IsTopologicalGroup G'] [T2Space G']
  [LocallyCompactSpace G'] [SecondCountableTopology G']
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace G'] [BorelSpace G']
  (Γ : Subgroup G) (Γ' : Subgroup G') [DiscreteTopology Γ']
  [MeasurableSpace Γ] [BorelSpace Γ] [MeasurableSpace Γ'] [BorelSpace Γ']
  [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]
  [MeasurableSpace (LeftQuotient Γ')] [BorelSpace (LeftQuotient Γ')]

/-- Two right Haar measures agreeing on the finite covolume of a discrete subgroup
are identified by an isomorphism carrying the subgroup onto the other one. -/
theorem map_eq_of_equal_count_covolumes (e : G ≃ₜ* G') (he : Γ.map e.toMonoidHom = Γ')
    (μ : Measure G) [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (μ' : Measure G') [μ'.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ'] [μ'.IsOpenPosMeasure]
    (ν : Measure (LeftQuotient Γ)) (ν' : Measure (LeftQuotient Γ'))
    (hν : IsCompatible Γ μ Measure.count ν) (hν' : IsCompatible Γ' μ' Measure.count ν')
    (hfin : ν Set.univ ≠ ⊤) (hmass : ν Set.univ = ν' Set.univ) : Measure.map e μ = μ' := by
  let eΓ := subgroupContinuousMulEquiv e Γ Γ' fun x => by
    rw [← he, Subgroup.mem_map]
    exact ⟨fun ⟨z, hz, hzx⟩ => e.injective hzx ▸ hz, fun hx => ⟨x, hx, rfl⟩⟩
  let eQ : LeftQuotient Γ ≃ₜ LeftQuotient Γ' := Global.LeftCosetSpace.congrHomeomorph Γ Γ' e he
  let μ₀ := Measure.map e μ
  let ν₀ := Measure.map eQ ν
  have h₀ : IsCompatible Γ' μ₀ Measure.count ν₀ := by
    have h := isCompatible_map_equiv e Γ Γ' eΓ (fun _ => rfl) eQ (fun _ => rfl)
      μ Measure.count ν hν
    have hcount : Measure.map eΓ (Measure.count : Measure Γ) = Measure.count := by
      ext S hS
      have hm : Measurable (eΓ : Γ → Γ') := eΓ.continuous.measurable
      rw [Measure.map_apply hm hS, Measure.count_apply (hm hS), Measure.count_apply hS,
        Set.encard_preimage_of_bijective eΓ.bijective]
    simpa only [hcount] using h
  have : μ₀.IsMulRightInvariant := isMulRightInvariant_map e μ
  have : IsFiniteMeasureOnCompacts μ₀ := IsFiniteMeasureOnCompacts.map μ e.toHomeomorph
  have : μ₀.IsOpenPosMeasure := e.continuous.isOpenPosMeasure_map e.surjective
  have : IsFiniteMeasureOnCompacts (Measure.count : Measure Γ') :=
    ⟨fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete⟩
  have : (Measure.count : Measure Γ').IsOpenPosMeasure :=
    ⟨fun _ _ hU => Measure.count_ne_zero hU⟩
  obtain ⟨a, _, ha⟩ := exists_eq_smul_of_isMulRightInvariant μ₀ μ'
  have hclosed : IsClosed (Γ' : Set G') := Subgroup.isClosed_of_discreteTopology
  have hs : ν' = a • ν₀ := by
    simpa only [one_smul] using h₀.smul_eq_smul hclosed hν' (a := a) (b := 1) ha (one_smul _ _).symm
  have hu : ν₀ Set.univ = ν Set.univ := by
    change Measure.map eQ ν Set.univ = _
    rw [Measure.map_apply eQ.continuous.measurable MeasurableSet.univ, Set.preimage_univ]
  have hmass' : ν' Set.univ = (a : ℝ≥0∞) * ν Set.univ := by
    rw [hs, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, hu]
  have hd : (a : ℝ≥0∞) * ν Set.univ = 1 * ν Set.univ := by
    rw [one_mul]
    exact hmass'.symm.trans hmass.symm
  have ha1 : a = 1 := ENNReal.coe_injective
    ((ENNReal.mul_left_inj (Measure.measure_univ_ne_zero.mpr hν.nonzero) hfin).mp hd)
  simpa only [ha1, one_smul] using ha.symm

end Langlands.QuotientIntegration
