# Weyl representatives fixing the pinned Chevalley origin

At the unadjusted split Chevalley origin, the value of each normalized
simple root coordinate at \(1\) is zero. This is the split instance of
Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Construction 6.1.17, printed p. 206 (PDF p. 237). The module uses this
normalization to identify normalizer points fixing the origin, including
the product associated with an orbit of adjacent simple-root pairs.

`SplitPinning.rootWeyl_smul_chevalleyApartmentOrigin` applies the apartment
opposite-factor fixed-point formula to the unit point. Its two opposite
factors have parameter \(-1\). Their product with the unit point is the
inverse of the pinned rank-one Weyl representative, so the representative
also fixes the origin.

`SplitPinning.chevalleyOriginStabilizer` is the subgroup of ambient
rational points obtained from the stabilizer in the torus normalizer.
For each adjacent pair, the ternary antidiagonal matrix is the product of
the two rank-one Weyl matrices in left, right, left order.
`SplitPinning.PartnerData.exists_pairOrbitSL3_gramSL3_smul_chevalleyApartmentOrigin`
uses closure of the stabilizer under products, first for this expression
and then for the product over the oriented pairs.

`GaloisCompatiblePinningData.chevalleyOrigin_smul_eq_of_pinning`
transports the fixed valuation to the base-changed torus via the pinning
isomorphism. If a relative normalizer element extends to an upper
normalizer element fixing that valuation,
`IntegerValuationBuildingData.chevalleyPoint_smul_eq_of_splitChevalleyOrigin`
descends the fixed-point equality by equivariance of torus-and-field
restriction.
