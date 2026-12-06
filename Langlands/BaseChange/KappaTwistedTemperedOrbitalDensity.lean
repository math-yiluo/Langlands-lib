import Langlands.BaseChange.KappaTwistedTemperedOrbitalDensityReduction
import Langlands.BaseChange.KappaTwistedTemperedTraceVanishing
import Langlands.BaseChange.KappaTrivialCentralizerRestrictionProof
import Langlands.BaseChange.KappaRestrictionOrbitalLocalNonvanishingProof
import Langlands.BaseChange.KappaRestrictionOrbitalDetectionProof

/-!
# Tempered `κ`-twisted traces detect regular `κ`-orbital integrals

The determinant-weighted density lemma of Waldspurger (Lemme III.1) follows
by applying the density reduction to the local and global detection theorems.
See `KappaTwistedTemperedOrbitalDensity.md`.
-/

namespace Langlands.BaseChange

universe u v uW

/-- Vanishing of all tempered irreducible `κ`-twisted traces implies vanishing
of the `κ`-orbital integral at every regular semisimple element. -/
theorem kappaTwistedTemperedOrbitalDensity :
    KappaTwistedTemperedOrbitalDensityStatement.{u, v, uW} :=
  kappaTwistedTemperedOrbitalDensity_of_inputs.{u, v, uW, uW}
    kappaTwistedTemperedTraceVanishing.{u, uW, uW}
    kappaTrivialCentralizerRestriction.{u, v}
    kappaRestrictionOrbitalLocalNonvanishing.{u, v}
    kappaRestrictionOrbitalDetection.{u, v, uW}

end Langlands.BaseChange
