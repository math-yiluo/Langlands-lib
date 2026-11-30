import Langlands.Automorphic.GroupSchemeHarishChandraFinitenessProof
import Langlands.Global.AdelicAutomorphicExponentDecompositionReduction
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicCuspidalProjectionDecompositionReduction
import Langlands.Global.AdelicCuspidalProjectionExistenceProof
import Langlands.Global.AdelicParabolicCuspidalVanishingProof

/-! # Cuspidal projections and their exponent decompositions -/

universe u

namespace Langlands.Global

/-- The constant term along a nested standard parabolic has a unique cuspidal projection
characterized by the norm-one Levi pairings. The projection is a finite sum of cuspidal
automorphic functions with generalized unnormalized exponents. -/
theorem cuspidalProjectionDecomposition : CuspidalProjectionDecompositionStatement.{u} :=
  cuspidalProjectionDecompositionReduction constantTermAutomorphy cuspidalProjectionExistence
    parabolicCuspidalVanishing
    (automorphicExponentDecompositionReduction
      Langlands.Automorphic.GroupSchemeFunctions.parabolicHarishChandraFiniteness)

end Langlands.Global
