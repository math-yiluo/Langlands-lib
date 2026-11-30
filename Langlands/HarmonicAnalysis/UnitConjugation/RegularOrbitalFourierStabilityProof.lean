import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalDensityProof
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalFourierStabilityFromDensity

/-!
# The space `D₀` is stable under the Fourier transform: proof

For the Lie algebra `A` of the unit group of a finite-dimensional semisimple algebra over a
nonarchimedean local field `F` of characteristic zero, the Fourier transform of a
Schwartz–Bruhat function all of whose regular orbital integrals vanish again has vanishing
regular orbital integrals. This is the Fourier half of Harish-Chandra's Lemma 3.16,
`LieAlgebraRegularOrbitalFourierStabilityStatement`, proved here as
`lieAlgebraRegularOrbitalFourierStability`.

The proof applies the implication `lieAlgebraRegularOrbitalFourierStabilityFromDensity`
(Theorem 3.1 implies the Fourier half of Lemma 3.16) to the proof
`lieAlgebraRegularOrbitalDensity` of Theorem 3.1.

Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups* (notes by
DeBacker and Sally, 1999), §3, printed p. 17, Theorem 3.1; §3.5, printed p. 28, Lemma 3.16.
-/

namespace Langlands.HarmonicAnalysis

universe u v

/-- **Harish-Chandra's Lemma 3.16, Fourier transforms.** On the Lie algebra of the unit group
of a finite-dimensional semisimple algebra over a nonarchimedean local field of characteristic
zero, the Fourier transform attached to a nontrivial unitary character, an invariant pairing
and an additive Haar measure maps the Schwartz–Bruhat functions with vanishing regular orbital
integrals to themselves. -/
theorem lieAlgebraRegularOrbitalFourierStability :
    LieAlgebraRegularOrbitalFourierStabilityStatement.{u, v} :=
  lieAlgebraRegularOrbitalFourierStabilityFromDensity lieAlgebraRegularOrbitalDensity

end Langlands.HarmonicAnalysis
