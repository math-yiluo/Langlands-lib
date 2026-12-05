import Langlands.Global.Factors.CuspidalPairEisensteinUnramifiedFactorizationReduction
import Langlands.Representation.Shahidi.UnramifiedOpenCellSumProof

/-! # Unramified factorization of the open-cell integral: proof

`cuspidalPairEisensteinUnramifiedFactorization` proves
`CuspidalPairEisensteinUnramifiedFactorizationStatement` by applying the implication
`cuspidalPairEisensteinUnramifiedFactorizationReduction` to the local unramified open-cell sum
`Shahidi.unramifiedOpenCellSum`. See the paired Markdown. -/

set_option autoImplicit false

universe u uQ

namespace Langlands.Global

/-- **Unramified factorization of the open-cell integral.** For actual cuspidal realizations
`T`, `T'` with unitary central characters, spectral presentations `P`, `P'` of `T`, `T'` and `Pd`
of `dualRealization T'`, a unitary character `ψ` of `𝔸` trivial on `F`, and a finite set `S` of
finite places containing the three exceptional sets and outside which every finite component of
`ψ` has conductor `𝒪_v`: for every section `φ` built from cusp forms spherical outside `S` there
is `σ` such that for `σ < Re s`, if the open-cell integrand is integrable, then
`L^S(1 + s, π × π') · I(φ, s) = I_S(φ, s)`. -/
theorem cuspidalPairEisensteinUnramifiedFactorization :
    CuspidalPairEisensteinUnramifiedFactorizationStatement.{u, uQ} :=
  cuspidalPairEisensteinUnramifiedFactorizationReduction.{u, uQ}
    Shahidi.unramifiedOpenCellSum.{u}

end Langlands.Global
