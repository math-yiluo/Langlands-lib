import Langlands.Automorphic.GroupSchemeHarishChandraFinitenessProof
import Langlands.Global.AdelicNormalizedExponentDecompositionReduction

/-! # Normalized exponent decomposition on adelic parabolic quotients -/

namespace Langlands.Global

/-- Mœglin–Waldspurger I.3.1–I.3.2; Delorme 2023, (3.2). Every automorphic function on
`U_P(𝔸) M_P(F) \ G(𝔸)` is a finite sum of automorphic functions on the same quotient with
normalized generalized exponents `λ ∈ 𝔞_{P,ℂ}^*`, for every maximal compact `K` with
`P_∅(𝔸) K = G(𝔸)`. -/
theorem adelicAutomorphicExponentDecomposition :
    AdelicAutomorphicExponentDecompositionStatement :=
  adelicNormalizedExponentDecompositionReduction
    Langlands.Automorphic.GroupSchemeFunctions.parabolicHarishChandraFiniteness

end Langlands.Global
