import Langlands.Global.AdelicIntertwiningRootFactorizationReduction
import Langlands.Global.AdelicIntertwiningRootFactorizationProof

/-! # Root-hyperplane continuation of intertwining operators

Bernstein–Lapid, Theorem 2.3 (3) and (6), number field case. The root factorization
`intertwiningRootFactorization` and the reduction `intertwiningRootFactorizationReduction`
give `IntertwiningRootHyperplaneContinuationStatement`. See
`AdelicIntertwiningRootHyperplaneContinuationProof.md`. -/

universe u

namespace Langlands.Global

/-- **Intertwining operators continue with singularities along root hyperplanes**
(Bernstein–Lapid, Theorem 2.3 (3) and (6), number field case). A continuation of `M(w, λ)φ`
whose coefficients factor through root forms has, in every linear coordinate system, its
singularities cleared near each point by a power of a product of unipotent root forms, with
the roots, the exponent and the neighborhood independent of the adelic point `g`. -/
theorem intertwiningRootHyperplaneContinuation :
    IntertwiningRootHyperplaneContinuationStatement.{u} :=
  intertwiningRootFactorizationReduction intertwiningRootFactorization

end Langlands.Global
