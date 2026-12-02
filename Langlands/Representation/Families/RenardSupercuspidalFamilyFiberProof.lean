import Langlands.Representation.Families.RenardSupercuspidalFamilyEndomorphismReduction
import Langlands.Representation.Families.SupercuspidalFamilyFiberIrreducibility
import Langlands.Representation.CuspidalSupport.UniformAdmissibilityProof

/-!
# Renard VI.8.6 Example: the fiber step, and the reduction to Theorem VI.8.5 alone

The published reduction `supercuspidalFamilyEndomorphism_of_statements` derives
`SupercuspidalFamilyEndomorphismStatement` (the Example after Renard's VI.8.6 Proposition)
from three inputs: Theorem VI.8.5 (`GenericInducedIrreducibilityStatement`), Jacquet's
theorem (`RationalPointsIrreducibleAdmissibleStatement`) and the fiber step
`SupercuspidalFamilyFiberStatement`.

This module proves the fiber step, `supercuspidalFamilyFiber`, from
`isIrreducible_supercuspidalFamilyFiber`. With Jacquet's theorem
`Langlands.CuspidalSupport.rationalPointsIrreducibleAdmissible` it then derives the Example
from Theorem VI.8.5 as its only hypothesis
(`supercuspidalFamilyEndomorphism_of_genericIrreducibility`). The module does not prove
`SupercuspidalFamilyEndomorphismStatement` itself.
-/

universe u v

namespace Langlands.Renard.AlgebraicFamily

open Langlands.Aubert.General Langlands.Aubert.General.RepresentedParabolic

/-- The fiber step of the VI.8.6 Example: at the evaluation point of an unramified
character `ψ`, the fiber of the induced universal family `i_P^G(ρ_B)` is irreducible
whenever the normalized induction of `σ ⊗ ψ` is. -/
theorem supercuspidalFamilyFiber : SupercuspidalFamilyFiberStatement.{u, v} := by
  intro k _ _ _ _ _ G hG _ _ P M U p l r hp hl hr hmul
  have := hG.isAffineHom
  exact isIrreducible_supercuspidalFamilyFiber hG p l r hp hl hr hmul

/-- **Renard VI.8.6 Example** from Theorem VI.8.5 as the only hypothesis. Jacquet's
theorem and the fiber step, the other two inputs of
`supercuspidalFamilyEndomorphism_of_statements`, are supplied by
`Langlands.CuspidalSupport.rationalPointsIrreducibleAdmissible` and
`supercuspidalFamilyFiber`. -/
theorem supercuspidalFamilyEndomorphism_of_genericIrreducibility
    (hGen : GenericInducedIrreducibilityStatement.{u, v}) :
    SupercuspidalFamilyEndomorphismStatement.{u, v} :=
  supercuspidalFamilyEndomorphism_of_statements hGen
    Langlands.CuspidalSupport.rationalPointsIrreducibleAdmissible supercuspidalFamilyFiber

end Langlands.Renard.AlgebraicFamily
