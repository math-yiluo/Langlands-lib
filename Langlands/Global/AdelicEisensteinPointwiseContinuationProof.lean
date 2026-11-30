import Langlands.Global.AdelicEisensteinContinuationProof
import Langlands.Global.AdelicEisensteinPointwiseFromFrechet

/-! # Pointwise meromorphic continuation of Eisenstein series for finite families -/

universe u

namespace Langlands.Global

/-- **Bernstein–Lapid, Theorem 2.3 (1), pointwise.** For a finite family of automorphic forms
on `U(𝔸) M(F) \ G(𝔸)` there are functions `E i` and one set `D` such that every
`λ ↦ E i λ g` is meromorphic in coordinates with domain `D`, and `E i λ` is the Eisenstein
series of the `i`-th form when the real part of `λ` is sufficiently regular. -/
theorem eisensteinPointwiseContinuation : EisensteinPointwiseContinuationStatement.{u} :=
  eisensteinPointwiseFromFrechet eisensteinMeromorphicContinuation

end Langlands.Global
