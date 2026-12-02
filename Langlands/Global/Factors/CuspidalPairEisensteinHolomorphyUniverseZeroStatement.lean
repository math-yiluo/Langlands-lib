import Langlands.Global.Factors.CuspidalPairEisensteinHolomorphyStatement

/-! # Continuation and imaginary-axis holomorphy of the generic coefficient of a
cuspidal-pair Eisenstein series, for number fields in `Type`

The instance at universe `0` of `CuspidalPairEisensteinHolomorphyStatement`: the number
field `F` ranges over `Type`. The statement itself, its conventions and its sources are
those of the universe-polymorphic proposition. See the paired Markdown. -/

set_option autoImplicit false

namespace Langlands.Global

/-- `CuspidalPairEisensteinHolomorphyStatement` for number fields `F : Type`. For actual
cuspidal realizations `T`, `T'` over such `F` with unitary central characters, a standard
additive character `ψ` and a section `φ` of the normalized induced representation from
`π ⊗ π'^∨` on the upper two-block parabolic of `GL_(r+t+2)`, there is a function `Ec`,
meromorphic on `ℂ` and analytic at every point of the imaginary axis, that equals the
generic Fourier coefficient `coeff ψ φ s` of the Eisenstein series on a right half-plane. -/
def CuspidalPairEisensteinHolomorphyUniverseZeroStatement : Prop :=
  CuspidalPairEisensteinHolomorphyStatement.{0}

end Langlands.Global
