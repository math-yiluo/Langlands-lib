# Stable conjugacy of regular points in a Kottwitz chart

`kottwitzRegularStableConjugacyComparison` proves the chart criterion for regular stable conjugacy used in comparing associated elements in Clozel (1990), §6.1, pp. 282–285.

A geometric conjugator preserves the multiplier and the characteristic polynomials. Surjectivity of the map from embeddings to places and injectivity of polynomial scalar extension give the local equalities, as in `charpoly_chart_of_isStablyConjugate`.

For the converse, extend the local characteristic polynomial identities to the geometric matrices. `geometric_conjugator_of_charpoly` constructs a conjugator for arbitrary geometric points satisfying those identities, separability for the first point and equality of multipliers. With positive rank, the separable characteristic polynomial criterion gives an invertible intertwiner at every embedding. Following the construction of `IsRegularSemisimple.isSemisimple` in `KottwitzRegularSphericalFundamentalLemmaProof`, order the embeddings and retain the inverse intertwiner on one label of each conjugate pair. On its partner use the antidiagonal inverse transpose. The tuple satisfies the similitude equation with multiplier one, and equivariance is automatic over the geometric field itself. It therefore comes from a geometric point.

The intertwining identity gives the conjugacy equation on the selected labels. At each partner, a matrix equals the common multiplier times the reversed transpose of the inverse at the selected label. This proves equality there too. Injectivity of the geometric matrix coordinates finishes the positive rank case. In rank zero, all matrix coordinates are equal and the multiplier equality suffices, so the identity conjugates the points.
