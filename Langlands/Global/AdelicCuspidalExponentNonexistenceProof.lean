import Langlands.Global.AdelicCuspidalExponentBoundednessProof
import Langlands.Global.AdelicCuspidalExponentNonexistenceReduction
import Langlands.Global.AdelicParabolicCuspidalVanishingProof
import Langlands.Global.AdelicConstantTermAutomorphyProof

/-! # Nonexistence of a nonzero form with only negative maximal cuspidal exponents
(Bernstein–Lapid, the lemma of §6.4) -/

universe u

namespace Langlands.Global

/-- **Bernstein–Lapid, the lemma of §6.4**, for automorphic functions on
`U_R(𝔸) M_R(F) \ G(𝔸)`: a function all of whose cuspidal exponents `(Q, μ)` have `Q` maximal
in `R`, `R = Q ∪ {β}`, with `⟨Re μ, β^∨⟩ < 0`, vanishes. -/
theorem cuspidalExponentNonexistence : CuspidalExponentNonexistenceStatement.{u} :=
  cuspidalExponentNonexistenceReduction
    cuspidalExponentBoundedness parabolicCuspidalVanishing constantTermAutomorphy

end Langlands.Global
