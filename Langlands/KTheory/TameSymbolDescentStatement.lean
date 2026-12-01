import Langlands.KTheory.TameResidue
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Valued.ValuationTopology

/-!
# Continuity of the tame symbol and surjectivity of the residue map

For a valuation `v : Valuation F ℤᵐ⁰` on a field, these propositions state the two remaining
assertions of Milnor, *Introduction to Algebraic K-Theory*, Lemma 11.5 and the sentence after
it: the tame symbol `tameSymbol v` is continuous for the valuation topology, with the discrete
topology on the units of the residue field, and for a surjective (normalized) valuation the
induced homomorphism `MilnorK2.tameResidue v` is onto. The file states them and does not
prove them.
-/

open scoped WithZero

namespace Langlands.KTheory

variable {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰)

/-- Continuity of the tame symbol (Milnor, Lemma 11.5): with the valuation topology of
`Valued.mk' v` on `F`, the unit topology on `Fˣ`, the product topology on `Fˣ × Fˣ` and the
discrete topology on the units of the residue field of `v.valuationSubring`, the map
`(a, b) ↦ tameSymbol v a b` is continuous. -/
def TameSymbolContinuousStatement : Prop :=
  letI : Valued F ℤᵐ⁰ := Valued.mk' v
  letI : TopologicalSpace (IsLocalRing.ResidueField v.valuationSubring)ˣ := ⊥
  Continuous fun p : Fˣ × Fˣ ↦ tameSymbol v p.1 p.2

/-- Surjectivity of the tame residue map (Milnor, the sentence after Lemma 11.5): if the
valuation `v` is surjective, the homomorphism `MilnorK2.tameResidue v` from `MilnorK2 F` to the
units of the residue field of `v.valuationSubring` is surjective. -/
def TameResidueSurjectiveStatement : Prop :=
  Function.Surjective v → Function.Surjective (MilnorK2.tameResidue v)

end Langlands.KTheory
