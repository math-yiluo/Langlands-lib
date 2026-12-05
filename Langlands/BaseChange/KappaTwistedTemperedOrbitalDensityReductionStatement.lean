import Langlands.BaseChange.KappaTwistedTemperedOrbitalDensityStatement
import Langlands.BaseChange.KappaTwistedTemperedTraceVanishingStatement
import Langlands.BaseChange.KappaTrivialCentralizerRestrictionStatement
import Langlands.BaseChange.KappaRestrictionOrbitalLocalNonvanishingStatement
import Langlands.BaseChange.KappaRestrictionOrbitalDetectionStatement

/-!
# The tempered density of `κ`-twisted traces from four statements

The implication from four statements to `KappaTwistedTemperedOrbitalDensityStatement`
(Waldspurger 1991, Lemme III.1): passage from tempered to all irreducible representations,
the description of the regular elements whose centralizer lies in the kernel of `κ ∘ det`,
local constancy of `κ`-orbital integrals near the elements of `GL_m(E)`, and the global
detection statement on open sets of `GL_m(E)`. Statement only; see the paired Markdown.
-/

namespace Langlands.BaseChange

/-- `KappaTwistedTemperedOrbitalDensityStatement.{u, v, uW}` follows from
`KappaTwistedTemperedTraceVanishingStatement.{u, uW, uV}`,
`KappaTrivialCentralizerRestrictionStatement.{u, v}`,
`KappaRestrictionOrbitalLocalNonvanishingStatement.{u, v}` and
`KappaRestrictionOrbitalDetectionStatement.{u, v, uV}`, where `uV` is the universe of the
representation spaces through which the argument passes. -/
def KappaTwistedTemperedOrbitalDensityReductionStatement.{u, v, uW, uV} : Prop :=
  KappaTwistedTemperedTraceVanishingStatement.{u, uW, uV} →
  KappaTrivialCentralizerRestrictionStatement.{u, v} →
  KappaRestrictionOrbitalLocalNonvanishingStatement.{u, v} →
  KappaRestrictionOrbitalDetectionStatement.{u, v, uV} →
  KappaTwistedTemperedOrbitalDensityStatement.{u, v, uW}

end Langlands.BaseChange
