# Rational points of a Lie-element centralizer

The theorem `RationalLie.stabilizerStatement` proves
[`StabilizerStatement`](RationalLie.md). Let $F$ be a nonarchimedean local
field, $G$ an affine group scheme locally of finite type over $F$ and
$x\in\operatorname{Lie}(G)(F)$. The subgroup
\[
  G(F)_x=\{g\in G(F)\mid\operatorname{Ad}(g)x=x\}
\]
used in the quotient integral is closed. If a closed immersion $j:J\to G$
of group schemes with $J$ affine represents the centralizer of $x$, then
$j(F)$ induces an isomorphism of topological groups $J(F)\simeq G(F)_x$.
The stabilizer has the subspace topology from $G(F)$.

## Identifying the subgroup

`stabilizer_eq_elementCentralizer` works over any field for affine $G$.
Write $C$ for the [centralizer functor](../../GroupScheme/Lie/ElementCentralizer.md)
of the tangent vector underlying $x$. The adjoint action of a rational section
$g$ uses its [coefficient point](../../GroupScheme/IntegralModel/AffineWeilPoints.md)
`AffineWeil.sectionsCoeffEquiv F G g`. On this affine test,
`Lie.mem_elementCentralizer_adjoint_iff` identifies membership in $C$ with
fixing the scalar extension of $x$. Over $F$ itself that extension is $x$
by `lieKernelMap_id` in additive notation.

Passing to the coefficient point precomposes $g$ with the isomorphism
`ringTestSelfIso F` from the coefficient test to the identity test on
$\operatorname{Spec} F$. The subgroup functor preserves membership under
restriction along this isomorphism and its inverse. The two restrictions
cancel, so the stabilizer is exactly the group of sections of $C$ on the
identity test.

## Closedness and the given point map

By [closed representability](../../GroupScheme/Lie/ElementCentralizerRepresentability.md),
`Lie.elementCentralizer_isClosedRepresentable` supplies a closed representative
for $C$. Its point map is a closed embedding because $F$ is Hausdorff.
The image is the group of sections just computed, so
`isClosed_rationalPoint_subgroup` gives closedness.

For the isomorphism, apply
[`rationalPointSubgroupHomeomorph`](../../AlgebraicGeometry/PointTopology/RepresentedSubgroup.md)
to the *given* $j$. Representability makes its point map a multiplicative
bijection onto the subgroup, and the embedding property gives continuity
in both directions for the subspace topology. By construction, the image
of a section $z$ in $G(F)$ is its postcomposition with $j$, exactly
`rationalPoints.map j z`. No regularity assumption on $x$ is needed.
