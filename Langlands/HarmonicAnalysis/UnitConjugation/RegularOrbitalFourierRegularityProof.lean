import Langlands.HarmonicAnalysis.UnitConjugation.EllipticFourierAveragingFromNormalizedBound
import Langlands.HarmonicAnalysis.UnitConjugation.EllipticRegularOrbitalFourierReduction
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicIwasawaProof
import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentInvariantSpanReduction
import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentOrbitalConvergenceProof
import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentOrbitalHomogeneityProof
import Langlands.HarmonicAnalysis.UnitConjugation.NormalizedCartanOrbitalBoundFromNilpotent
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalFourierDescentReduction
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalFourierRegularityReduction

/-! # Local summability of Fourier transforms of regular orbital integrals -/

namespace Langlands.HarmonicAnalysis

open UnitConjugation

universe u v

/-- The discriminant-normalized orbital integrals of a Schwartz–Bruhat test are bounded
on the regular part of every Cartan. -/
theorem normalizedCartanOrbitalBound : NormalizedCartanOrbitalBoundStatement.{u, v} :=
  normalizedCartanOrbitalBoundFromNilpotent
    (lieAlgebraNilpotentInvariantSpanReduction lieAlgebraNilpotentOrbitalConvergence)
    lieAlgebraNilpotentOrbitalHomogeneity

/-- Compact truncations of the central quotient average of the Fourier transform of a
test supported on the elliptic locus converge to a locally integrable density. -/
theorem ellipticFourierAveraging : EllipticFourierAveragingStatement.{u, v} :=
  ellipticFourierAveragingFromNormalizedBound normalizedCartanOrbitalBound

/-- Subgroup Howe finiteness implies local summability of the Fourier
transforms of regular elliptic subgroup orbital distributions. -/
theorem subgroupEllipticRegularOrbitalFourierRegularity :
    SubgroupEllipticRegularOrbitalFourierRegularityStatement.{u, v} :=
  subgroupEllipticRegularOrbitalFourierReduction
    (ellipticFourierWeightedAveragingFromNormalizedBound normalizedCartanOrbitalBound)

/-- **Harish-Chandra's Theorem 1.1, local summability.** The Fourier transform of the
orbital distribution of a regular element of a finite-dimensional semisimple algebra over
a characteristic-zero nonarchimedean local field is given by a locally integrable
function. -/
theorem regularOrbitalFourierRegularity : RegularOrbitalFourierRegularityStatement.{u, v} :=
  RegularOrbitalFourierRegularityReduction.regularOrbitalFourierRegularityReduction
    (ellipticRegularOrbitalFourierReduction ellipticFourierAveraging)
    (regularOrbitalFourierDescentReduction idempotentParabolicIwasawa)

end Langlands.HarmonicAnalysis
