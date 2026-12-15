# Square integrability from a comparison with integral multiplicities

`KPWeightedTraceDiscretenessStatement` concerns the cover in
`KPPrefixTestMatchingStatement`. For each scalar Haar measure there is a
covering central Haar measure with the following properties. Every covering
test supported sufficiently near the identity admits a linear test giving
central average matching simultaneously for all characters with open kernel.
Suppose that for all such simultaneous matches, without a support restriction,
the sum of the traces of a family of genuine admissible representations with
natural number multiplicities converges in the `HasSum` sense to a constant
times the trace of an irreducible square-integrable linear representation.
Then each term of positive multiplicity having a unitary central character is
square-integrable modulo the center. The constant may be any complex number.
The statement allows arbitrary Haar measures on the groups and on the
quotient by the covering center.

## Proof

`kpWeightedTraceDiscreteness` uses `kpPrefixTestMatching` for both kinds of
test. Fix a maximal two-block shape and take a sufficiently small compact open
subgroup $K$ with the block Iwahori contractions. Apply the comparison to its
indicator. After cancelling the positive volume, the weighted dimensions of
$K$-fixed vectors are summable natural numbers, hence only finitely many are
nonzero. The lemma `truncate_contracting` adjoins the selected positive-weight
index to this finite support. Every weighted trace of a normalized contracting
double coset vanishes outside this finite set. Indeed the weight vanishes or
the trace is computed by compression to a zero-dimensional space.

For the covered prefix element $t$, apply the comparison on the normalized
tests of $Kt^{2k}K$ for $k>0$. By averaged matching and
`kpContractingMatchedDensity`, the finite trace sum equals a fixed multiple
of an integral against the matched density. The multiple includes the ratio
of the linear Haar measure to the pushforward of the covering measure, the
number of roots of unity and the inverse of the absolute value factor in the
density identity. The density estimate supplies decay after multiplication by
the Jacquet character to the power $2k$. Now `kpContractingTraceDecay`
applies to these finite positive sums for all maximal shapes.
