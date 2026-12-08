import Langlands.Representation.NormalizedIntertwining.AdjacentIntegralComparison

/-!
# The compact restrictions of induced sections

The compact restrictions of the sections of `I(π, s)` form a subspace of the compact chart that
does not depend on `s`, since every compact restriction extends to every parameter.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData} {N : ℕ}

section ChartRange

variable {B : BlockShape N} {π : Blocks.{uF, uV} T B}

variable (T B π) in
/-- The compact restrictions of sections; they do not depend on the parameter. -/
def chartRange : Submodule ℂ (CompactChart T B π) :=
  LinearMap.range (compactRestriction (π := π) (s := 0))

theorem compactRestriction_mem_chartRange {s : Fin B.length → ℂ} (f : induced T B π s) :
    compactRestriction f ∈ chartRange T B π :=
  ⟨extendParameter f 0, compactRestriction_extendParameter f 0⟩

theorem exists_compactRestriction_eq {φ : CompactChart T B π} (h : φ ∈ chartRange T B π)
    (s : Fin B.length → ℂ) : ∃ f : induced T B π s, compactRestriction f = φ := by
  obtain ⟨f₀, rfl⟩ := h
  exact ⟨extendParameter f₀ s, compactRestriction_extendParameter f₀ s⟩

end ChartRange

end Langlands.NormalizedIntertwining
