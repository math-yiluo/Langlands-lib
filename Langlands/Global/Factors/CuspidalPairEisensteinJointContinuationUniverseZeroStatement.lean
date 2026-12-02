import Langlands.Global.Factors.CuspidalPairEisensteinJointContinuationStatement

/-! # Joint continuation of the cuspidal-pair Eisenstein series for number fields in `Type`

The instance of `CuspidalPairEisensteinJointContinuationStatement` at universe `0`: the
Eisenstein series on `GL_(r+t+2)` induced from an actual cuspidal pair over a number field
`F : Type` continues meromorphically in `s` with jointly continuous local pole clearing and is
holomorphic on `Re s = 0`. See the paired Markdown. -/

set_option autoImplicit false

namespace Langlands.Global

/-- `CuspidalPairEisensteinJointContinuationStatement` for number fields `F : Type`. For actual
cuspidal realizations `T`, `T'` with unitary central characters and every section `φ` of the
normalized induced representation from `π ⊗ π'^∨` on the upper two-block parabolic of `GL_N`,
`N = r + t + 2`, there are `E` and `σ` such that `E s` is the actual Eisenstein sum for
`σ < Re s`, near every `s₀` some `(s - s₀)^m E` agrees off `s₀` with a function of `(s, g)`
that is jointly continuous, holomorphic in `s` and left `GL_N(F)`-invariant, and `m = 0` with
`h s₀ = E s₀` when `Re s₀ = 0`. -/
def CuspidalPairEisensteinJointContinuationUniverseZeroStatement : Prop :=
  CuspidalPairEisensteinJointContinuationStatement.{0}

end Langlands.Global
