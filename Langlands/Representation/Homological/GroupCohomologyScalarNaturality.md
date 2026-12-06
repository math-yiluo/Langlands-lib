# Scalar comparison and restriction in group cohomology

Let \(K\to L\) be a field extension and \(i\colon H\to G\) a group
homomorphism. A representation map from the restriction along \(i\) of
\(B\) to \(B'\) gives the group cohomology map that first restricts the
arguments of an inhomogeneous cochain along \(i\) and then applies the
coefficient map to its values.

`Langlands.Cohomology.groupCohomologyRestrictScalarsIso_map` shows that
the restriction-of-scalars isomorphism for group cohomology commutes
with this map. Restricting the scalar action on cochain values commutes
with both operations on the cochain. The comparison on cohomology
follows by naturality of the homology isomorphism for the exact
restriction-of-scalars functor.

`Langlands.Cohomology.groupCohomologyScalarComparison_map` applies this
identity to a square with coefficients over \(K\) and \(L\). The two
paths of the scalar comparison square agree if the coefficient maps
commute after restriction along \(i\). On a pure tensor the scalar
comparison is induced by its coefficient map followed by the
restriction-of-scalars isomorphism, with the scalar acting by
multiplication. Functoriality and the first identity therefore give
the equality on pure tensors, which generate the source.
