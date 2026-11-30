import Langlands.BaseChange.ProperInducedVanishingOrbitalReduction
import Langlands.BaseChange.TwistedTemperedOrbitalDensity
import Langlands.BaseChange.TwoBlockTwistedOrbitalDescent

/-! # Test functions killing properly induced twisted traces

See `ProperInducedVanishingOrbital.md`.
-/

namespace Langlands.BaseChange

universe u v uW

/-- A Schwartz–Bruhat function on `GL_{r+1}(E)` whose twisted traces vanish on all irreducible
representations properly induced from irreducible admissible σ-stable representations of
standard Levi subgroups has σ-orbital integrals vanishing off the σ-elliptic set. -/
theorem properInducedVanishingOrbital : ProperInducedVanishingOrbitalStatement.{u, v, uW} :=
  properInducedVanishingOrbital_of_descent_of_density
    twoBlockTwistedOrbitalDescent twistedTemperedOrbitalDensity

end Langlands.BaseChange
