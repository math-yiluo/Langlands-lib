# Positive subgroup indices for matching ordinary classes

For a rational representative in a local Lie family, let $T$ be the torus
representing its Levi centralizer. Write $K_T$ for its maximal compact subgroup
of rational points and $P_T$ for the subgroup of points whose successive
residue-characteristic power iterates converge to the identity.
`LocalLieFamily.StabilizerTorus.compactOrder` is the positive integer
$[K_T:P_T]$ of `LieSumData.compactOrder`, evaluated on that centralizer.
This construction tracks the change of normalization between the two subgroups
in the ordinary orbital integral.

`LieSumData.compactOrder_iso` proves invariance under isomorphism over the
same field. The continuous isomorphism on points identifies the source with
the fixed points of the identity on the target. Hence the compact and positive
subgroups are the respective inverse images. The relative index formula for
inverse images and surjectivity give equality.

For an unramified stage of degree $\ell^r$ with $\ell$ prime,
`LocalLieFamily.ScalarComparison.compactOrder_modEq` shows that the upper
index at the corresponding class is congruent to the lower index modulo
$\ell$. The field inclusion preserves the condition that an integer has
positive valuation, so the residue characteristics coincide. Apply
`TorusFixedPoints.compactOrder_modEq` to the Frobenius action on the base
change of $T$ supplied by `TorusFixedPoints.ofStage`. Conjugating the Levi
comparison by the rational element relating the representatives matches
their Lie elements exactly. The isomorphism of their represented
centralizers given by `GeometricLie.scalarCentralizer` then identifies the
index on the base change with the required upper index.
