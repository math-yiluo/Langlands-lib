import Langlands.Global.Factors.CuspidalPairBoundaryNonvanishingStatement

/-!
# Nonvanishing of partial cuspidal pair L-functions on `Re s = 1`, number fields in `Type`

The instance of `CuspidalPairBoundaryNonvanishingStatement` (Shahidi 1981, Theorem 5.2,
for actual cuspidal realizations with unitary central characters) at number fields
`F : Type`. The factor universe `uQ` of the spectral presentations stays a parameter.
See the paired Markdown for the statement in full and its sources.
-/

set_option autoImplicit false

universe uQ

namespace Langlands.Global

/-- **Shahidi (1981), Theorem 5.2**, for actual cuspidal realizations over a number
field `F : Type`.

This is `CuspidalPairBoundaryNonvanishingStatement.{0, uQ}`: for a number field
`F : Type` with compact adelic quotient, actual cuspidal realizations `T`, `T'` of
`GL_(r+1)`, `GL_(t+1)` with unitary central characters, spectral presentations `P`, `P'`
of them in the factor universe `uQ`, and a finite set `S` of finite places containing
both exceptional sets, the partial L-function `L^S(s, Π × Π')` exists as a meromorphic
function on `ℂ`, and every meromorphic function represented by the partial Euler
product has nonpositive order at every point `1 + iy` with `y` real. -/
def CuspidalPairBoundaryNonvanishingUniverseZeroStatement : Prop :=
  CuspidalPairBoundaryNonvanishingStatement.{0, uQ}

end Langlands.Global
