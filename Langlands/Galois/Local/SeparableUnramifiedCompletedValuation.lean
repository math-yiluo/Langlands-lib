import Langlands.Galois.Local.SeparableUnramifiedNormedCompletion
import Mathlib.RingTheory.Valuation.Discrete.Basic

/-! The valuative extension to the completed maximal unramified field. -/

noncomputable section

namespace Langlands.LocalGalois.Separable.UnramifiedCompletion

open ValuativeRel

universe u

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

/-- The valuation relation from the ultrametric norm on the completion. -/
scoped instance completedValuativeRel : ValuativeRel (CompletedField F) :=
  ValuativeRel.ofValuation NormedField.valuation

theorem completed_vle_iff (x y : CompletedField F) : x ≤ᵥ y ↔ ‖x‖ ≤ ‖y‖ := Iff.rfl

/-- Extending scalars to the completed field preserves and reflects valuation comparisons. -/
scoped instance completedValuativeExtension : ValuativeExtension F (CompletedField F) where
  vle_iff_vle a b := by
    rw [completed_vle_iff, norm_algebraMap_completedField, norm_algebraMap_completedField,
      localNormedField_le, Valuation.vle_iff_le (valuation F)]

theorem completed_integer_iff (x : CompletedField F) :
    x ∈ Set.range (algebraMap ↥𝒪[CompletedField F] (CompletedField F)) ↔ ‖x‖ ≤ 1 := by
  have h : valuation (CompletedField F) x ≤ 1 ↔ ‖x‖ ≤ 1 := by
    rw [← Valuation.vle_one_iff, completed_vle_iff, norm_one]
  constructor
  · rintro ⟨z, rfl⟩
    exact h.mp z.property
  · exact fun hx => ⟨⟨x, h.mpr hx⟩, rfl⟩

/-- The completed extension has the original value group and a discrete valuation ring.
Every completed unramified automorphism preserves its integral scalars in both directions. -/
def CompletedValuationStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F],
    let L := CompletedField F
    Function.Bijective (ValuativeExtension.mapValueGroupWithZero F L) ∧
    ValuativeRel.IsDiscrete L ∧ IsDiscreteValuationRing ↥𝒪[L] ∧
    ∀ (σ : Gal(inertiaFixedField F/F)) (x : L),
      completedFieldAut F σ x ∈ Set.range (algebraMap ↥𝒪[L] L) ↔
        x ∈ Set.range (algebraMap ↥𝒪[L] L)

end Langlands.LocalGalois.Separable.UnramifiedCompletion
