import Langlands.Global.Factors.CuspidalPairEisensteinSemilocalNumeratorReduction
import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanNumeratorProof

/-! # The semilocal numerator of the cuspidal-pair Eisenstein open-cell integral

`cuspidalPairEisensteinSemilocalNumerator` proves
`CuspidalPairEisensteinSemilocalNumeratorStatement` by applying the reduction
`cuspidalPairEisensteinSemilocalNumeratorReduction` to the archimedean numerator
`cuspidalPairEisensteinArchimedeanNumerator`. See the paired Markdown. -/

set_option autoImplicit false

universe u

namespace Langlands.Global

/-- **The semilocal numerator of the cuspidal-pair Eisenstein open-cell integral.** For two
actual cuspidal realizations with unitary central characters, a standard additive character
and a finite set `S` of finite places, there is a finite set `S₀ ⊇ S` of finite places such
that for every `s₀` with `Re s₀ = 0` some section of the cuspidal pair, spherical outside `S₀`,
has a partial open-cell integral over the matrices integral outside `S₀` that agrees on a right
half-plane with a meromorphic function analytic and nonzero at `s₀`. -/
theorem cuspidalPairEisensteinSemilocalNumerator :
    CuspidalPairEisensteinSemilocalNumeratorStatement.{u} :=
  cuspidalPairEisensteinSemilocalNumeratorReduction.{u}
    cuspidalPairEisensteinArchimedeanNumerator.{u}

end Langlands.Global
