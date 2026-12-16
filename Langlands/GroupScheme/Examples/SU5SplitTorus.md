# A maximal split torus of a five-dimensional special unitary group

In `Langlands.GroupScheme.SU5`, let `L/k` be any separable quadratic
extension of fields in the same universe. `form k L` has two hyperbolic
planes and one line of norm one. The indices in order are `pos 0`, `pos 1`,
`middle`, `neg 0`, `neg 1`. The Gram matrix exchanges the two ends of
each plane and fixes the middle line. It squares to the identity and is
Hermitian. `group k L` is its special unitary group scheme, connected
reductive by [HermitianMatrixGroupSplitting](HermitianMatrixGroupSplitting.md).

The inclusion of the split two-dimensional torus acts on the planes by
independent reciprocal pairs of scalars. It is a closed immersion by
[HermitianHyperbolicSplitTorus](HermitianHyperbolicSplitTorus.md).
The faithful matrix representation bounds split rank by the Witt index,
which is at most two by dimension. The proof of `maximal` applies this
bound to the dimension of the displayed torus.

Over any field `F`, `coord F` gives the two coordinate characters of
`torus F`. Write these as $e_1,e_2$. The ordered weights of `diagonalMap F`
are $e_1,e_2,0,-e_1,-e_2$. Here the middle index is the pivot of the
special linear diagonal torus. Its entry is one since the other entries
have product one. Evaluating on scheme points proves `restrict_rootChar`,
which takes the root for a pair of indices to the difference of their weights.

The compatibility `inclusion_splittingIso` identifies this diagonal action
over `L` with the base change of `inclusion k L`. The proof compares matrices
on every test scheme. Projection to the first factor of the split coefficient
algebra recovers the original scalar sections, as in the rank-one calculation
of [HermitianRootUnitRelativeRoots](HermitianRootUnitRelativeRoots.md).
