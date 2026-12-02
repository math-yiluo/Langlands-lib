import Langlands.BaseChange.EllipticOrbitalCoefficientContinuityProof
import Langlands.BaseChange.OrbitalCoefficientAverage

/-! # Elliptic orbital integrals of square-integrable coefficients of `GL_n`

Clozel's Proposition 5 (ii) for `GL_n(F)`: the orbital integral at a regular elliptic element
of a coefficient of an irreducible square-integrable representation equals the inverse formal
degree times the coefficient at the identity times the character value. -/

universe u uV

namespace Langlands.BaseChange

/-- **Clozel 1991, §3, Proposition 5 (ii) for `GL_n`.** For an irreducible representation `π`
of `GL_n(F)` that is square-integrable modulo the center, with formal degree `d`, and a regular
elliptic `γ` at which the character of `π` has the value `c`, the orbital integral
`∫_{G/Z} ℓ(π(g γ g⁻¹) v) dμ(gZ)` converges absolutely and equals `d⁻¹ ℓ(v) c`. The local
`L¹` bound and the continuity at `γ` of the orbital integrals
(`ellipticOrbitalCoefficientContinuity`) feed the averaging argument of
`ellipticOrbitalCoefficient_of_continuity`. -/
theorem ellipticOrbitalCoefficient : EllipticOrbitalCoefficientStatement.{u, uV} :=
  ellipticOrbitalCoefficient_of_continuity ellipticOrbitalCoefficientContinuity

end Langlands.BaseChange
