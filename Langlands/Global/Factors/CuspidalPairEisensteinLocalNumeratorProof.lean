import Langlands.Global.Factors.CuspidalPairEisensteinLocalNumeratorReduction
import Langlands.Global.Factors.CuspidalPairEisensteinOpenCellConvergenceProof
import Langlands.Global.Factors.CuspidalPairEisensteinUnramifiedFactorizationReduction
import Langlands.Global.Factors.CuspidalPairEisensteinSemilocalNumeratorReduction
import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanNumeratorProof
import Langlands.Representation.Shahidi.UnramifiedOpenCellSumProof

/-! # The local numerator of the cuspidal-pair Eisenstein open-cell integral

`cuspidalPairEisensteinLocalNumerator` proves `CuspidalPairEisensteinLocalNumeratorStatement`
by supplying the three premises of `cuspidalPairEisensteinLocalNumeratorReduction`:

* the convergence of the open-cell integral, `cuspidalPairEisensteinOpenCellConvergence`;
* the unramified factorization, obtained from `cuspidalPairEisensteinUnramifiedFactorizationReduction`
  applied to the local unramified open-cell sum `Shahidi.unramifiedOpenCellSum`;
* the semilocal numerator, obtained from `cuspidalPairEisensteinSemilocalNumeratorReduction`
  applied to the archimedean numerator `cuspidalPairEisensteinArchimedeanNumerator`.

See the paired Markdown. -/

set_option autoImplicit false

universe u uQ

namespace Langlands.Global

/-- **The local numerator of the cuspidal-pair Eisenstein open-cell integral.** Take two actual
cuspidal realizations with unitary central characters, spectral presentations of both, a
standard additive character and a finite set `S` of finite places containing both exceptional
sets. There is one finite set `S₀ ⊇ S` of finite places such that at every `s₀` with
`Re s₀ = 0` some section `φ` and some `c`, meromorphic on `ℂ` and analytic and nonzero at `s₀`,
satisfy `c s = L^(S₀)(1 + s, π × π') · openCellIntegral ψ φ s` on a right half-plane. -/
theorem cuspidalPairEisensteinLocalNumerator :
    CuspidalPairEisensteinLocalNumeratorStatement.{u, uQ} :=
  cuspidalPairEisensteinLocalNumeratorReduction.{u, uQ}
    cuspidalPairEisensteinOpenCellConvergence.{u}
    (cuspidalPairEisensteinUnramifiedFactorizationReduction.{u, uQ}
      Shahidi.unramifiedOpenCellSum.{u})
    (cuspidalPairEisensteinSemilocalNumeratorReduction.{u}
      cuspidalPairEisensteinArchimedeanNumerator.{u})

end Langlands.Global
