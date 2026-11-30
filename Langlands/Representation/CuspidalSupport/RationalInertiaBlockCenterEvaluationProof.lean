import Langlands.Representation.CuspidalSupport.RationalInertiaBlockCenterEvaluationReduction
import Langlands.Representation.CuspidalSupport.RationalNormKernelOrbitProof
import Langlands.Representation.CuspidalSupport.RationalSummandHomEquivalenceProof
import Langlands.Representation.CuspidalSupport.RationalSummandCenterGroupAlgebraProof

/-! # Renard VI.4.5, Proposition: the center of the inertia block acts by evaluation

For an irreducible cuspidal `π`, the group algebra `ℂ[T/⁰G]` is isomorphic as a ring
to the center of the inertia block `M(G)[π]`, by an isomorphism that sends `c · 1` to
the scalar `c` on every object and the class of `t ∈ T` to the scalar `ω(t)` on every
unramified twist `π ⊗ ω`. The conditional reduction
`rationalInertiaBlockCenterEvaluation_of_inputs` is applied to the proofs of its three
inputs: VI.3.2(i) (`rationalNormKernelOrbit`), the VI.4.1 Theorem
(`rationalSummandHomEquivalence`) and the Proposition of VI.4.4
(`rationalSummandCenterGroupAlgebra`). -/

namespace Langlands.CuspidalSupport

universe uF uV

/-- **Renard VI.4.5, Proposition.** For an irreducible cuspidal `π`, there is a ring
isomorphism `e : ℂ[T/⁰G] ≃+* Z(M(G)[π])` such that `e (c · 1)` acts on every object of
the block by `c`, and the image of the class of `t ∈ T` acts on every unramified twist
`π ⊗ ω` by `ω(t)`. -/
theorem rationalInertiaBlockCenterEvaluation :
    RationalInertiaBlockCenterEvaluationStatement.{uF, uV} :=
  rationalInertiaBlockCenterEvaluation_of_inputs rationalNormKernelOrbit.{uF, uV}
    rationalSummandHomEquivalence.{uF, uV} rationalSummandCenterGroupAlgebra.{uF, uV}

end Langlands.CuspidalSupport
