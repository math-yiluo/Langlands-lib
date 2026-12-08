import Langlands.Representation.Unitary.IntegratedOperator
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! # Integrated actions on open subgroups -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped CompactlySupported

namespace Langlands.Analysis

variable {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
  (U : OpenSubgroup G)

/-- Extend a compactly supported continuous test on an open subgroup by zero. -/
def extendOpenSubgroupTest (f : C_c(U.toSubgroup, ℂ)) : C_c(G, ℂ) :=
  ⟨⟨Subtype.val.extend (f : U.toSubgroup → ℂ) 0,
    f.hasCompactSupport.continuous_extend_zero U.isOpen f.continuous⟩,
    f.hasCompactSupport.extend_zero continuous_subtype_val⟩

@[simp]
theorem extendOpenSubgroupTest_apply_coe (f : C_c(U.toSubgroup, ℂ)) (g : U.toSubgroup) :
    extendOpenSubgroupTest U f (g : G) = f g :=
  Subtype.val_injective.extend_apply _ _ _

theorem extendOpenSubgroupTest_apply_of_not_mem (f : C_c(U.toSubgroup, ℂ)) {g : G}
    (hg : g ∉ U) : extendOpenSubgroupTest U f g = 0 := by
  apply Function.extend_apply'
  rintro ⟨g, rfl⟩
  exact hg g.property

variable [MeasurableSpace G] [BorelSpace G] {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  (μ : Measure G) (π : G →* (V →L[ℂ] V))
  (hπnorm : ∀ g x, ‖π g x‖ = ‖x‖)
  (hπmeas : ∀ x : V, AEStronglyMeasurable (fun g => π g x) μ)
  (hUmeas : ∀ x : V, AEStronglyMeasurable (fun g : U.toSubgroup => π g x)
    (μ.comap U.toSubgroup.subtype))

/-- Integrating the restricted action with the pulled-back measure agrees
with integrating the ambient action against the zero extension. -/
theorem integratedIsometricAction_openSubgroup (f : C_c(U.toSubgroup, ℂ))
    (hf : Integrable f (μ.comap U.toSubgroup.subtype))
    (hf' : Integrable (extendOpenSubgroupTest U f) μ) :
    integratedIsometricAction (μ.comap U.toSubgroup.subtype) (π.comp U.toSubgroup.subtype)
      (fun g x => hπnorm g x) hUmeas f hf =
    integratedIsometricAction μ π hπnorm hπmeas (extendOpenSubgroupTest U f) hf' := by
  apply ContinuousLinearMap.ext
  intro x
  change (∫ g : U.toSubgroup, f g • π (g : G) x ∂(μ.comap U.toSubgroup.subtype)) =
    ∫ g : G, extendOpenSubgroupTest U f g • π g x ∂μ
  calc
    _ = ∫ g : U.toSubgroup, extendOpenSubgroupTest U f (g : G) • π g x
          ∂(μ.comap U.toSubgroup.subtype) := by simp only [extendOpenSubgroupTest_apply_coe]
    _ = ∫ g in (U : Set G), extendOpenSubgroupTest U f g • π g x ∂μ := by
      rw [← integral_subtype_comap U.isOpen.measurableSet]
      rfl
    _ = _ := by
      rw [← integral_indicator U.isOpen.measurableSet]
      apply integral_congr_ae
      filter_upwards [] with g
      by_cases hg : g ∈ U
      · exact indicator_of_mem hg _
      · rw [indicator_of_notMem hg, extendOpenSubgroupTest_apply_of_not_mem U f hg, zero_smul]

end Langlands.Analysis
