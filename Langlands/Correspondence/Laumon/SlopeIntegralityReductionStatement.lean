import Langlands.Correspondence.Laumon.SlopeIntegrality
import Langlands.LocalFactor.Ramification.LocalSwanIntegralityStatement

/-!
# Reduction of the integrality of ℓ-adic slopes to its three inputs
-/

namespace Langlands.Henniart.Laumon

/-- Laumon, Théorème (2.1.2.6), p. 153, as a consequence of three inputs: the exactness of
the slope decomposition (`SlopesExactStatement`), the finite model of the positive breaks
(`FiniteInertiaPositiveBreakModelStatement`) and the integrality of the Swan conductor of
finite inertia (`Langlands.Ramification.Local.FiniteInertiaSwanIntegralityStatement`,
Serre, *Local Fields*, VI §2, Theorem 1 and Corollary 1′) imply `SlopeIntegralityStatement`,
in the same universes. -/
def SlopeIntegralityReductionStatement.{u₁, u₂, u₃, u₄} : Prop :=
  SlopesExactStatement.{u₁, u₂, u₃, u₄} →
    FiniteInertiaPositiveBreakModelStatement.{u₁, u₂, u₄} →
    Langlands.Ramification.Local.FiniteInertiaSwanIntegralityStatement.{u₁, u₂, u₄} →
    SlopeIntegralityStatement.{u₁, u₂, u₃, u₄}

end Langlands.Henniart.Laumon
