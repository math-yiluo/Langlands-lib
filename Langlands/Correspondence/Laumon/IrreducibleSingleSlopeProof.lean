import Langlands.Correspondence.Laumon.IrreducibleSingleSlopeReduction
import Langlands.Correspondence.Laumon.SlopesProof

/-!
# An irreducible representation has a single slope

This module proves `IrreducibleSingleSlopeStatement` (`irreducibleSingleSlope`) by applying
the implication `irreducibleSingleSlope_of_slopesExact` to `slopesExact`.
-/

universe u₁ u₂ u₃ u₄

namespace Langlands.Henniart.Laumon

/-- An irreducible continuous ℓ-adic representation with a finite model has the single slope
`s(V) / rank(V)`, and its slope summand is the whole space (Laumon 1987, (2.1.2.4)–(2.1.2.5)). -/
theorem irreducibleSingleSlope : IrreducibleSingleSlopeStatement.{u₁, u₂, u₃, u₄} :=
  irreducibleSingleSlope_of_slopesExact.{u₁, u₂, u₃, u₄} slopesExact.{u₁, u₂, u₃, u₄}

end Langlands.Henniart.Laumon
