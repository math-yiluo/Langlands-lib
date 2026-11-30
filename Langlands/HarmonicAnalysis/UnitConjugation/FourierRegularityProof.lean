import Langlands.HarmonicAnalysis.UnitConjugation.ConjugationDomainProof
import Langlands.HarmonicAnalysis.UnitConjugation.FourierRegularityReduction
import Langlands.HarmonicAnalysis.UnitConjugation.HoweFinitenessProof
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalDensityProof
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalFourierRegularityProof

/-!
# Harish-Chandra's Theorem 4.4: local summability on the Lie algebra of `Aˣ`, proof

This module proves `Langlands.HarmonicAnalysis.LieAlgebraFourierRegularityStatement`
(`lieAlgebraFourierRegularity`), the local summability clause of Harish-Chandra's Theorem 4.4
for the Lie algebra `A` of the unit group of a finite-dimensional semisimple algebra over a
nonarchimedean local field of characteristic zero. It applies the derivation
`lieAlgebraFourierRegularityReduction` of Harish-Chandra's §4 to the proofs of its four inputs:
Howe's finiteness theorem `lieAlgebraHoweFiniteness` (Theorem 12.1), the density of regular
orbital integrals `lieAlgebraRegularOrbitalDensity` (Theorem 3.1), the existence of `G`-domains
`lieAlgebraConjugationDomain` (Lemma 4.3) and the local summability of the Fourier transforms of
regular orbital integrals `regularOrbitalFourierRegularity` (Theorem 1.1).

Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups* (notes by
DeBacker and Sally, 1999), Theorem 4.4, printed p. 31, clause (1) with the local summability.
-/

universe u v

namespace Langlands.HarmonicAnalysis

/-- **Harish-Chandra's Theorem 4.4, local summability clause**, for the unit group of a
finite-dimensional semisimple algebra `A` over a nonarchimedean local field of characteristic
zero: the Fourier transform of a conjugation-invariant distribution on `A` supported in the
closure of the saturation of a compact set is given by a locally integrable function. -/
theorem lieAlgebraFourierRegularity : LieAlgebraFourierRegularityStatement.{u, v} :=
  lieAlgebraFourierRegularityReduction lieAlgebraHoweFiniteness lieAlgebraRegularOrbitalDensity
    lieAlgebraConjugationDomain regularOrbitalFourierRegularity

end Langlands.HarmonicAnalysis
