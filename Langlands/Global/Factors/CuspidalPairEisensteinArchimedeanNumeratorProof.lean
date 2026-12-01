import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetReduction
import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetProof

/-! # The archimedean numerator of the cuspidal-pair Eisenstein open-cell integral

`cuspidalPairEisensteinArchimedeanNumerator` proves
`CuspidalPairEisensteinArchimedeanNumeratorStatement` by applying the finite-place lifting
`cuspidalPairEisensteinArchimedeanJacquetReduction` to the archimedean Jacquet theorem
`cuspidalPairEisensteinArchimedeanJacquet`. See the paired Markdown. -/

set_option autoImplicit false

universe u

namespace Langlands.Global

/-- **The archimedean numerator of the cuspidal-pair Eisenstein open-cell integral.** For two
actual cuspidal realizations with unitary central characters and a standard additive character,
one finite set `S₁` of finite places serves every `s₀` with `Re s₀ = 0`: some section of the
cuspidal pair, spherical outside `S₁`, has an archimedean open-cell integral that converges
absolutely on a right half-plane and agrees there with a meromorphic function analytic and
nonzero at `s₀`. -/
theorem cuspidalPairEisensteinArchimedeanNumerator :
    CuspidalPairEisensteinArchimedeanNumeratorStatement.{u} :=
  cuspidalPairEisensteinArchimedeanJacquetReduction.{u}
    cuspidalPairEisensteinArchimedeanJacquet.{u}

end Langlands.Global
