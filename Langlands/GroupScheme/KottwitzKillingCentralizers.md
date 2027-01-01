# Comparing ambient Killing forms via torus centralizers

`kottwitzKillingCentralizers` proves `KottwitzKillingCentralizersStatement`.
The comparison on the common center and the trace decompositions on the
individual covering factors are hypotheses. The proof combines them without
changing the prescribed maps into the ambient groups.

## Brackets on the factors

In `KillingCentralizers.mem_bracket_span`, let $A$ be a finite-dimensional
Lie algebra with trivial radical over a field of characteristic zero. Write
$I=[A,A]$ and let $J$ be its Killing orthogonal complement. The Killing
criterion and the complement theorem for ideals give $A=I\oplus J$.
Every bracket of two elements of $J$ is in $I$ and also in $J$, since $J$
is an ideal. Hence $J$ is an abelian ideal and vanishes. Thus the brackets
span $A$.

`factor_span` applies this argument to the Lie algebra of the entire
simply connected cover $\prod_t C_t$. Its radical vanishes by
`Lie.semisimpleLieAlgebraCharZero`. For a vector in the Lie algebra of
$C_t$, first lift along the coordinate inclusion. Projecting recovers the
vector by `Lie.CentralDerived.proj_self`. By induction on the bracket span,
the projection followed by the given map to the ambient Lie algebra takes
the lift into the span of brackets of images from $C_t$. Both differentials
preserve brackets. This argument only needs semisimplicity for the product.

## From the zero weight to the ambient Lie algebra

For a map $i$ from a split torus to $G$, let $m:M\to G$ represent its
centralizer. `centralizer_equiv` uses `SubgroupFunctor.lie_eq_range` to
describe the range of $dm$ by membership of the dual-number point in the
centralizer. By `Lie.mem_torusCentralizer_iff_mem_weightSpace_zero` this
is exactly the zero weight space for $i$. The monomorphism $m$ has injective
differential, giving a linear equivalence onto that space.

`summands` composes this equivalence with `Lie.centralDerivedSum` for $M$.
The inverse puts a zero weight vector into center and factor coordinates.
The sum of their images in the ambient Lie algebra is the original vector
by functoriality and linearity of $dm$. The factors commute with the center
and with one another because $dm$ preserves brackets.

Apply this construction to both groups. `kottwitzKillingAssembly` uses
the bracket spans and commutations to combine the restricted comparisons
on the coordinate spaces, with total index $\sum_t r(t)$.
`TraceDecomposition.change` transports the result to the zero weights.
Finally `kottwitzKillingZeroWeight` extends it to the full Lie algebras
using the equal ambient dimensions and splitness of the two tori.
