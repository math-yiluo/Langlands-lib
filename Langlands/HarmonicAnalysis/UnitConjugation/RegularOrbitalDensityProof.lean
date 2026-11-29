import Langlands.HarmonicAnalysis.UnitConjugation.EllipticFourierAveragingFromNormalizedBound
import Langlands.HarmonicAnalysis.UnitConjugation.EllipticRegularOrbitalFourierReduction
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicIwasawaProof
import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentOrbitalConvergenceProof
import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentOrbitalHomogeneityProof
import Langlands.HarmonicAnalysis.UnitConjugation.NormalizedCartanOrbitalBoundFromNilpotent
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalDensityFromLocalSummability
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalFourierDescentReduction
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalFourierRegularityReduction

/-! # Harish-Chandra's regular orbital density theorem for unit group Lie algebras -/

namespace Langlands.HarmonicAnalysis

open UnitConjugation

universe u v

/-- Regular orbital integrals determine invariant distributions on the Lie algebra of the
unit group of a finite-dimensional semisimple local algebra. -/
theorem lieAlgebraRegularOrbitalDensity : LieAlgebraRegularOrbitalDensityStatement.{u, v} := by
  have hConvergence : LieAlgebraNilpotentOrbitalConvergenceStatement.{u, v} :=
    lieAlgebraNilpotentOrbitalConvergence
  have hHomogeneity : LieAlgebraNilpotentOrbitalHomogeneityStatement.{u, v} :=
    lieAlgebraNilpotentOrbitalHomogeneity
  have hBound := normalizedCartanOrbitalBoundFromNilpotent
    (lieAlgebraNilpotentInvariantSpanReduction hConvergence) hHomogeneity
  have hFourier := RegularOrbitalFourierRegularityReduction.regularOrbitalFourierRegularityReduction
    (ellipticRegularOrbitalFourierReduction (ellipticFourierAveragingFromNormalizedBound hBound))
    (regularOrbitalFourierDescentReduction idempotentParabolicIwasawa)
  exact lieAlgebraRegularOrbitalDensityFromLocalSummability hFourier hConvergence hHomogeneity

end Langlands.HarmonicAnalysis
