import Langlands.Global.AdelicRootHyperplaneReduction
import Langlands.Global.AdelicPositiveChamberProof
import Langlands.Global.AdelicIntertwiningRootHyperplaneContinuationProof
import Langlands.Global.AdelicEisensteinRootHyperplaneContinuationProof

/-! # Singularities of intertwining operators and Eisenstein series along root hyperplanes

Bernstein–Lapid, Theorem 2.3 (6), number field case. The reduction
`rootHyperplaneReduction` applied to the nonemptiness of the positive chamber
(`positiveChamberNonempty`) and to the two root-hyperplane continuations
(`intertwiningRootHyperplaneContinuation` and `eisensteinRootHyperplaneContinuation`) gives
`RootHyperplaneSingularitiesStatement`. See `AdelicRootHyperplaneProof.md`. -/

universe u

namespace Langlands.Global

/-- **Intertwining operators** (Bernstein–Lapid, Theorem 2.3 (6), number field case). For every
continuation of `M(w, λ)φ` by finitely many meromorphic coefficients, in every linear coordinate
system and near every point, a power of a product of unipotent root forms clears the poles,
with the roots, the exponent and the neighborhood independent of the adelic point `g`. -/
theorem intertwiningRootHyperplane : IntertwiningRootHyperplaneStatement.{u} :=
  intertwiningRootHyperplane_of_continuation positiveChamberNonempty
    intertwiningRootHyperplaneContinuation

/-- **Eisenstein series** (Bernstein–Lapid, Theorem 2.3 (6), number field case). For every
pointwise meromorphic continuation of `E(φ, λ)`, in every linear coordinate system and near
every point, a power of a product of unipotent root forms clears the poles, with the roots,
the exponent and the neighborhood independent of the adelic point `g`. -/
theorem eisensteinRootHyperplane : EisensteinRootHyperplaneStatement.{u} :=
  eisensteinRootHyperplane_of_continuation positiveChamberNonempty
    eisensteinRootHyperplaneContinuation

/-- **Bernstein–Lapid, Theorem 2.3 (6)**, number field case: the singularities of `M(w, λ)φ`
and of `E(φ, λ)` lie along root hyperplanes. -/
theorem rootHyperplaneSingularities : RootHyperplaneSingularitiesStatement.{u} :=
  rootHyperplaneReduction positiveChamberNonempty
    ⟨intertwiningRootHyperplaneContinuation, eisensteinRootHyperplaneContinuation⟩

end Langlands.Global
