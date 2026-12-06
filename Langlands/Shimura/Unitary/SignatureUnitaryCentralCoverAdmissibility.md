# Admissibility across the scalar central cover

Let \(U\) be the unitary group of the signature form in positive dimension and
let \(S\) be its determinant-one subgroup. For a subgroup \(K\) of \(U\) containing
the scalar circle, write \(L\) for the preimage of \(K\) in \(S\).
`signatureUnitarySubgroupCover` sends \((z,s)\) in \(\mathbb T\times L\) to \(zs\)
in \(K\).

If the scalar product \(zs\) belongs to \(K\), multiplying by \(z^{-1}\) shows
that \(s\) belongs to \(L\). This identifies the preimage of \(K\) under
`signatureUnitaryCentralCover` with \(\mathbb T\times L\).
`isOpenQuotientMap_signatureUnitarySubgroupCover` uses this homeomorphism and
restricts the open quotient map to the preimage of \(K\).

`isAdmissible_signatureDetOneRestrict_iff` compares the two subgroup
admissibility conditions for an action on a complex normed space whose scalar
circle acts by a continuous character \(c\). Each \(K\)-intertwiner is also an
\(L\)-intertwiner for the restricted finite-dimensional source. In the other
direction, twist a finite-dimensional source \(\tau\) on \(L\) to the action
\((z,s)\mapsto c(z)\tau(s)\) on \(\mathbb T\times L\). An \(L\)-intertwiner
becomes an intertwiner from this source into the action pulled back from \(K\).
`finiteDimensional_intertwiningMap_of_isQuotientMap` supplies finite
dimensionality on the cover, and the map on intertwiner spaces is injective.

The comparison follows from the open quotient map in
`SignatureUnitaryCentralCoverTopology`, the scalar action formula in
`SignatureUnitaryCentralCoverRepresentations`, and the quotient inflation
result in `AdmissibleGKInflation`.
