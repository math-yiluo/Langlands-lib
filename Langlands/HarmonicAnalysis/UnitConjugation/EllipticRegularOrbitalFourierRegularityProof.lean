import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalFourierRegularityProof

/-!
# The elliptic case of Harish-Chandra's Theorem 1.1: proof

`ellipticRegularOrbitalFourierRegularity` proves
`EllipticRegularOrbitalFourierRegularityStatement`: the Fourier transform of the orbital
distribution of a regular elliptic element of a finite-dimensional semisimple algebra over
a characteristic-zero nonarchimedean local field is given by a locally integrable function.

The proof applies `ellipticRegularOrbitalFourierReduction`, which derives the elliptic case
from the local summability of central quotient Fourier averages, to
`ellipticFourierAveraging`, which proves that summability
(`EllipticFourierAveragingStatement`).
-/

namespace Langlands.HarmonicAnalysis

universe u v

/-- **Harish-Chandra's Theorem 1.1, local summability, elliptic case.** The Fourier
transform of the orbital distribution of a regular elliptic element of a finite-dimensional
semisimple algebra over a characteristic-zero nonarchimedean local field is given by a
locally integrable function. The field and algebra universes are independent. -/
theorem ellipticRegularOrbitalFourierRegularity :
    EllipticRegularOrbitalFourierRegularityStatement.{u, v} :=
  ellipticRegularOrbitalFourierReduction ellipticFourierAveraging

end Langlands.HarmonicAnalysis
