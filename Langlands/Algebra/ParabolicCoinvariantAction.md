# The descended Lie action and parabolic centre

The map `quotientLieAction` descends a Lie representation to a quotient
by an invariant subspace. Evaluating an enveloping operator commutes
with taking the quotient, by induction on sums and products of Lie
generators and scalars.

Let `N` be a Lie subalgebra and let `j` map a Lie algebra into its
normalizer. Commuting an operator from `j` past an operator from `N`
shows that the sum of the images of `N` is stable under `j`.
Thus `normalizerCoinvariantLie` acts on the quotient by that sum.

Suppose all positive integral eigenvectors for the adjoint action of
`H` belong to `N`. The right ideal `positiveRightIdeal H` acts with
image in the sum of the `N`-images. Suppose each central element `z`
acts on the original module by the scalar `κ z`, and a centre map `p`
makes `z` congruent to the enveloping image of `p z` modulo that ideal.
Then `p z` acts on the coinvariants by the same scalar `κ z`. This is the
compatibility of `normalizerCoinvariantLie` with `exists_centerProjection`.
