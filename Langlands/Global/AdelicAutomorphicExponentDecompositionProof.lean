import Langlands.Automorphic.GroupSchemeHarishChandraFinitenessProof
import Langlands.Global.AdelicAutomorphicExponentDecompositionReduction

/-! # Exponent decomposition on adelic parabolic quotients -/

universe u

namespace Langlands.Global

/-- An automorphic function on a standard parabolic quotient is a finite sum of automorphic
functions with generalized unnormalized exponents. Each summand is cuspidal along the parabolic
when the original function is cuspidal along it. -/
theorem automorphicExponentDecomposition : AutomorphicExponentDecompositionStatement.{u} :=
  automorphicExponentDecompositionReduction.{u}
    Langlands.Automorphic.GroupSchemeFunctions.parabolicHarishChandraFiniteness.{u}

end Langlands.Global
