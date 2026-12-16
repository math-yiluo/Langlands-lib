# Affine charts of the relative Lie scheme

For a commutative ring `A`, the two components of `affineThickeningMap A`
from `Spec A[ε]` to `Spec A × dualSpec` come from the inclusion of constant
coefficients and the coefficient map from integral dual numbers sending
ε to ε. `RelativeVectorAffineStatement` asserts that this morphism is an
isomorphism for every `A`.

Let `G` be affine over `Spec R`, where `R` is an arbitrary commutative ring.
The statement also asserts the existence of a `RelativeVector G`. For **each**
such model `V`, it asserts the existence and uniqueness of an isomorphism
`e` from `vectorScheme G` to `V.X` with the following property
(`IsRelativeVectorChart`). Take any `R`-algebra `A` and any element `x` of
the identity kernel on `A[ε]`, written additively. Send its `vectorPoints`
point through `e` and interpret it using `V.points`. Precomposing the
resulting morphism by `affineThickeningMap A` recovers the underlying
`Spec A[ε] → G` of `x`.

The comparison is required to intertwine every action satisfying
`RepresentsAdjoint` with `V.adjointAction` on every scheme test over
`Spec R`. The ambient action and the identity kernel use the same group
scheme. No smoothness hypothesis enters this comparison.

## Origin

The relative Lie scheme with adjoint action is motivated by Ngô Bảo Châu,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §1.1 pp. 8–9, §1.3.3 p. 11 and §2.1 p. 29. The chart criterion
is derived by comparing the symmetric algebra construction in
`Langlands.GroupScheme.Lie.VectorScheme` with the kernel on arbitrary
schemes in `Langlands.GroupScheme.Lie.RelativeVector`. The affine comparison
of thickenings is the product version of dual-number base change over the
integers.
