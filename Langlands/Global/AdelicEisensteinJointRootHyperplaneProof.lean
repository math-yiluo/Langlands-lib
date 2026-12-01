import Langlands.Global.AdelicEisensteinJointRootHyperplaneReduction
import Langlands.Global.AdelicPositiveChamberProof
import Langlands.Global.AdelicEisensteinContinuationProof
import Langlands.Global.AdelicRootHyperplaneReduction
import Langlands.Global.AdelicEisensteinRootHyperplaneContinuationProof

/-! # Root-hyperplane form of Eisenstein series, jointly in the parameter and the group variable

Bernstein–Lapid, Theorem 2.3 (1), (6) and the Corollary of §8.6, number field case: near any
point, a single root product clears the poles of the continued Eisenstein series, and the cleared
family is jointly continuous, holomorphic in the parameter and left `G(F)`-invariant. This file
proves the Library statement `EisensteinJointRootHyperplaneStatement`. -/

universe u

namespace Langlands.Global

/-- The root-hyperplane form of Eisenstein series jointly in `(λ, g)` (Bernstein–Lapid,
Theorem 2.3 (1), (6) and the Corollary of §8.6, number field case): a proof of
`EisensteinJointRootHyperplaneStatement`.

`eisensteinJointRootHyperplaneReduction` derives the statement from the nonempty positive chamber
(`positiveChamberNonempty`), the uniform-growth-valued meromorphic continuation
(`eisensteinMeromorphicContinuation`) and the scalar root-hyperplane form, which
`eisensteinRootHyperplane_of_continuation` gives from the positive chamber and the pointwise
continuation with root-hyperplane poles (`eisensteinRootHyperplaneContinuation`). -/
theorem eisensteinJointRootHyperplane : EisensteinJointRootHyperplaneStatement.{u} :=
  eisensteinJointRootHyperplaneReduction positiveChamberNonempty
    eisensteinMeromorphicContinuation
    (eisensteinRootHyperplane_of_continuation positiveChamberNonempty
      eisensteinRootHyperplaneContinuation)

end Langlands.Global
