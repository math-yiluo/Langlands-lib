import Langlands.Correspondence.HenniartLadicTwistBijectionProof
import Langlands.Correspondence.HenniartLaumonDeligneFromFourier

/-!
# Laumon's numerical statement over Laurent-series fields

Proof of `LaumonNumericalStatement` (Henniart (1988), §4.3): the implication
`laumonNumerical_of_ladicTwistBijection` of
`Langlands.Correspondence.HenniartLaumonDeligneFromFourier` applied to
`laumonLadicTwistBijection` (module `Langlands.Correspondence.HenniartLadicTwistBijectionProof`).
-/

universe u v

namespace Langlands.Henniart

/-- **Laumon's numerical statement** (Henniart (1988), §4.3): over the Laurent-series field of a
finite field, for `s ≥ 1` and every torsion number `f` dividing `gcd (d + 1, s)`, the refined
Weil strata of ranks `d + 1` and `d + s + 1` at Swan exponent `s` have the same extended
cardinality (`LaumonNumericalStatement`); from `laumonNumerical_of_ladicTwistBijection` and
`laumonLadicTwistBijection`. -/
theorem laumonNumerical : LaumonNumericalStatement.{u, v} :=
  laumonNumerical_of_ladicTwistBijection laumonLadicTwistBijection

end Langlands.Henniart
