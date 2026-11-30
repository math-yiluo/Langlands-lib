import Langlands.Correspondence.Laumon.SlopeIntegralityReduction
import Langlands.Correspondence.Laumon.SlopesProof
import Langlands.Correspondence.Laumon.FiniteInertiaPositiveBreakModelProof
import Langlands.LocalFactor.Ramification.LocalSwanIntegralityProof

/-!
# Integrality of ℓ-adic slopes: proof

This module proves `Langlands.Henniart.Laumon.SlopeIntegralityStatement` (Laumon,
Théorème (2.1.2.6)) by applying `slopeIntegralityReduction` to its three inputs:
`slopesExact` (`SlopesExactStatement`), `finiteInertiaPositiveBreakModel`
(`FiniteInertiaPositiveBreakModelStatement`) and
`Langlands.Ramification.Local.finiteInertiaSwanIntegrality`
(`Langlands.Ramification.Local.FiniteInertiaSwanIntegralityStatement`).
-/

namespace Langlands.Henniart.Laumon

universe u₁ u₂ u₃ u₄

/-- **Laumon, Théorème (2.1.2.6).** For `ℓ` different from the residue characteristic and a
continuous ℓ-adic representation with a finite model of a group `H` embedded in the Galois group
with image containing inertia, every slope is rational, `λ · dim W` is an integer for every
inertia-stable subspace `W` of the slope-`λ` summand, and the Swan conductor is a natural
number. -/
theorem slopeIntegrality : SlopeIntegralityStatement.{u₁, u₂, u₃, u₄} :=
  slopeIntegralityReduction.{u₁, u₂, u₃, u₄} slopesExact.{u₁, u₂, u₃, u₄}
    finiteInertiaPositiveBreakModel.{u₁, u₂, u₄}
    Langlands.Ramification.Local.finiteInertiaSwanIntegrality.{u₁, u₂, u₄}

end Langlands.Henniart.Laumon
