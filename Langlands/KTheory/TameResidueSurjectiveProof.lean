import Langlands.KTheory.TameSymbolDescentStatement

/-!
# Surjectivity of the tame residue map

The tame residue of the Milnor symbol of a valuation-ring unit and a uniformizer
is the reduction of that unit. This proves `TameResidueSurjectiveStatement v`
using a uniformizer supplied by surjectivity of `v`. See Milnor, *Introduction
to Algebraic K-Theory*, p. 98, following Lemma 11.5.
-/

open scoped WithZero

namespace Langlands.KTheory

variable {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰)

/-- Every residue-field unit is the tame residue of the symbol of a lift and a uniformizer. -/
theorem tameResidue_surjective : TameResidueSurjectiveStatement v := by
  intro hv z
  obtain ⟨p, hp⟩ := hv (WithZero.exp (-1))
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact WithZero.exp_ne_zero (hp.symm.trans (map_zero v))
  let π := Units.mk0 p hp0
  have hπ : valuationOrder v π = 1 := by
    simp [valuationOrder, π, hp]
  obtain ⟨u, hu⟩ := v.valuationSubring.surjective_unitGroupToResidueFieldUnits z
  exact ⟨MilnorK2.symbol F (u : Fˣ) π,
    (MilnorK2.tameResidue_symbol_unitGroup_uniformizer v u π hπ).trans hu⟩

end Langlands.KTheory
