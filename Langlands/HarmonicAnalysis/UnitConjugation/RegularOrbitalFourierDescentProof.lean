import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalFourierDescentReduction
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicIwasawaProof

/-!
# Parabolic descent for Harish-Chandra's Theorem 1.1: proof

This module proves `RegularOrbitalFourierDescentStatement` (`regularOrbitalFourierDescent`), with
independent universes for the field and the algebra, by applying the implication
`regularOrbitalFourierDescentReduction` from compact Iwasawa factorization for idempotent
parabolics to the proof `idempotentParabolicIwasawa` of that factorization.
-/

namespace Langlands.HarmonicAnalysis

universe u v

/-- **Parabolic descent for Harish-Chandra's Theorem 1.1.** For a finite-dimensional semisimple
algebra `A` over a nonarchimedean local field of characteristic zero, an idempotent `e` and an
element `X` of the centralizer `M` of `e` that is regular in `A`, local integrability of the
Fourier transform of the orbital distribution of `X` in `M` implies it in `A`. -/
theorem regularOrbitalFourierDescent : RegularOrbitalFourierDescentStatement.{u, v} :=
  regularOrbitalFourierDescentReduction idempotentParabolicIwasawa

end Langlands.HarmonicAnalysis
