import Langlands.Galois.Local.SeparableUnramifiedCompletedValuation
import Langlands.Galois.Local.SeparableUnramifiedArithmeticProof

/-! Completion preserves the value group of the maximal unramified field. -/

noncomputable section

namespace Langlands.LocalGalois.Separable.UnramifiedCompletion

open ValuativeRel UniformSpace.Completion

universe u

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

private lemma norm_eq_of_close {K : Type*} [NormedField K] [IsUltrametricDist K]
    {x y : K} (h : dist x y < ‖x‖) : ‖x‖ = ‖y‖ := by
  rw [dist_eq_norm, sub_eq_add_neg] at h
  simpa only [norm_neg] using IsUltrametricDist.norm_eq_of_add_norm_lt_max
    (h.trans_le (le_max_left _ _))

/-- A sufficiently close unramified approximation has exactly the same norm. -/
theorem completed_norm_from_base (x : CompletedField F) :
    ∃ a : F, ‖algebraMap F (CompletedField F) a‖ = ‖x‖ := by
  by_cases hx : x = 0
  · exact ⟨0, by rw [map_zero, hx]⟩
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp
    (denseRange_coe (α := NormedFixedField F)) x ‖x‖ (norm_pos_iff.mpr hx)
  have he : ‖x‖ = ‖(y : CompletedField F)‖ := norm_eq_of_close (K := CompletedField F) hy
  obtain ⟨a, ha⟩ := fixedFieldValuesFromBase F (fixedFieldEquiv F y)
  refine ⟨a, ?_⟩
  rw [norm_algebraMap_completedField, he, UniformSpace.Completion.norm_coe]
  exact congrArg (fun z : NNReal => (z : ℝ)) ha.symm

theorem completed_value_bijective :
    Function.Bijective (ValuativeExtension.mapValueGroupWithZero F (CompletedField F)) := by
  refine ⟨ValuativeExtension.mapValueGroupWithZero_strictMono.injective, ?_⟩
  intro γ
  obtain ⟨x, rfl⟩ := ValuativeRel.valuation_surjective γ
  obtain ⟨a, h⟩ := completed_norm_from_base F x
  refine ⟨valuation F a, ?_⟩
  rw [ValuativeExtension.mapValueGroupWithZero_valuation]
  exact le_antisymm
    ((Valuation.vle_iff_le _).mp ((completed_vle_iff F _ _).mpr h.le))
    ((Valuation.vle_iff_le _).mp ((completed_vle_iff F _ _).mpr h.ge))

theorem completedFieldAut_integer (σ : Gal(inertiaFixedField F/F)) (x : CompletedField F) :
    completedFieldAut F σ x ∈ Set.range (algebraMap ↥𝒪[CompletedField F] (CompletedField F)) ↔
      x ∈ Set.range (algebraMap ↥𝒪[CompletedField F] (CompletedField F)) := by
  rw [completed_integer_iff, completed_integer_iff,
    (completedFieldAut_isometry F σ).norm_map_of_map_zero (map_zero _) x]

theorem completedValuation : CompletedValuationStatement.{u} := by
  intro K _ _ _ _ L
  let f := ValuativeExtension.mapValueGroupWithZero K L
  have h : Function.Bijective f := completed_value_bijective K
  have hm : StrictMono f := ValuativeExtension.mapValueGroupWithZero_strictMono
  let e : ValueGroupWithZero K ≃*o ValueGroupWithZero L :=
    { MulEquiv.ofBijective f.toMonoidHom h with map_le_map_iff' := hm.le_iff_le }
  let eℤ := e.symm.trans (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)
  refine ⟨h, (ValueGroupWithZero.nonempty_orderMonoidIso_withZeroMulInt_iff.mp ⟨eℤ⟩).1,
    ?_, completedFieldAut_integer K⟩
  let v := valuation L
  let E := e.trans (ValueGroupWithZero.orderMonoidIso v)
  let E' := (Units.mapEquiv E.toMulEquiv).trans WithZero.unitsWithZeroEquiv
  let : IsCyclic v.valueGroup := E'.isCyclic.mp inferInstance
  let : Nontrivial (ValueGroupWithZero K)ˣ :=
    ValuativeRel.isNontrivial_iff_nontrivial_units.mp inferInstance
  let : Nontrivial v.valueGroup := E'.symm.surjective.nontrivial
  exact Valuation.valuationSubring_isDiscreteValuationRing v

end Langlands.LocalGalois.Separable.UnramifiedCompletion
