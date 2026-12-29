import Langlands.Stabilization.Local.Weighted.Expansions.DualCosets

/-! # Unitary lifts of the compact character indices in III.2.6 -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u

/-- Choose extensions on all algebraic indices of the twist axes, with a
continuous unitary realization at every continuous compact character. -/
def UnitaryLiftStatement : Prop :=
  ∀ {D : Type u} [CommGroup D] [TopologicalSpace D] [IsTopologicalGroup D]
    (C : Subgroup D), IsOpen (C : Set D) → IsCompact (C : Set D) →
    ∃ extend : (C →* ℂˣ) → D →* ℂˣ,
      (∀ χ (c : C), extend χ c.val = χ c) ∧
      ∀ χ : C →* ℂˣ, Continuous χ → ∃ κ : PontryaginDual D,
        (∀ y, (κ y : ℂ) = (extend χ y : ℂ)) ∧ compactCharacter C κ = χ

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.UnitaryLiftStatement
