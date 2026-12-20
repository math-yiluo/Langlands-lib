# Norm fibres and rational conjugacy classes in direct products

`Langlands.Endoscopy.Tempered.DirectProduct.normProduct` proves
[`NormProductStatement`](NormProductStatement.md) for a finite family of charts over a
field of characteristic zero. It takes geometric uniqueness in each factor as a
hypothesis. The assertions about rational representatives also take the individual
systems of representatives as input.

## Geometric points and norms

The [geometric norm chart](../SimultaneousTransfer/GeometricNorm.md) uses a common
torus point in its two orbit equations. In `productChart_iff`, evaluation at each
index recovers the torus point and both conjugators in that factor. Conversely,
choose these three witnesses together for each index. The two pointwise equalities
give the product equations by function extensionality. Applying this to the
projected target and the source after scalar extension gives `productMatches_iff`.

By `TraceFormula.mem_twistedCentralizer_piTwist`, membership in the full twisted
centralizer is coordinatewise. If the product centralizer is abelian, insert two
elements of the same factor centralizer into that coordinate, with identity entries
elsewhere. Evaluating the commutation equality at that coordinate gives commutation
in the factor. Conversely, the factor equalities give commutation in the product.
Combining `abelianStabilizer_piTwist` with the chart comparison proves
`productStrong_iff` by assembling or projecting **geometric** source witnesses.
There is no need for a rational source point in this step.

The geometric conjugators for `productStable_iff` and `productTwistedStable_iff`
assemble and project in the same way. Target conjugacy is computed in the auxiliary
group $J$, while matching uses its projection to $H$.

Fix a rational match $\delta$. In one factor, `Geometry.UniqueClass` puts any
other match in the geometric twisted orbit of $\delta$. Conversely, if $a$ sends
$\delta$ to $\delta'$ over the algebraic closure and $x$ was the source conjugator
for $\delta$, use $xa$ for $\delta'$. Indeed `TwistedSpace.conj_mul` composes the
right action in that order. The torus point and the target conjugator stay fixed.
Applying this equivalence in every factor proves `productMatches_iff_twistedStable`.
Thus the rational matching set, when nonempty, is the set of rational points in
one geometric twisted orbit. On the strong locus this is one twisted stable class.

## Rational representatives

For `isTwistedConjugate_piTwist`, the equation $x^{-1}p\theta(x)=q$ for rational
points of the product is equivalent to its coordinate equations, and a choice of
one rational conjugator per coordinate gives a product conjugator. Thus for a
coordinatewise relation, the coverage part of [`IsClassSystem`](CycleDescentStatement.md)
gives a tuple of representative indices for every point satisfying the relation.
Conversely, a conjugate of a tuple of representatives satisfies it in each factor.
If two tuples represent the same rational class, each pair of indices agrees by
factor uniqueness. This proves `isClassSystem_piTwist`.

`productLists` applies this lemma to the source matches and to the target stable
classes. On the target, the product of identity twists acts by the identity.
A match supplies a source index tuple by coverage, and any such tuple supplies a
match by taking the identity conjugator. Hence no match exists precisely when the
product of the source index types is empty. By `isEmpty_pi` this is equivalent to
some factor index type being empty. This also handles the empty family of factors,
whose product has the empty tuple.
