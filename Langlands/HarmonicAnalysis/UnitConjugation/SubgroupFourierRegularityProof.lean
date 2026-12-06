import Langlands.HarmonicAnalysis.UnitConjugation.ConjugationDomainProof
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupFourierRegularityReduction
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupRegularOrbitalDensity

/-! # Fourier local integrability for distributions invariant under a large subgroup of units -/

namespace Langlands.HarmonicAnalysis

universe u v

/-- The Fourier transform of a compactly orbit-supported subgroup-invariant distribution
has a locally integrable density. -/
theorem lieAlgebraSubgroupFourierRegularity : LieAlgebraSubgroupFourierRegularityStatement.{u, v} :=
  lieAlgebraSubgroupFourierRegularityReduction subgroupCompactHoweFiniteness
    lieAlgebraSubgroupRegularOrbitalDensity lieAlgebraConjugationDomain

end Langlands.HarmonicAnalysis
