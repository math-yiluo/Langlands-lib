# Minimal chambers and weights on the zero group

The estimates here compare the two weights in the order-zero Schwartz
seminorm with linear forms on the chamber. They are consequences of the
Iwasawa and Cartan decompositions and the normalized spherical function
monotonicity theorem.

## Choice of chamber and lower bound

`IwasawaCoordinates.exists_minimalPair` realizes prescribed Iwasawa
coordinates by a minimal parabolic pair. As in
`MinimalParabolicPairRestrictedRegularProof`, take the image of the split
Lie subalgebra in the ambient algebra and the given regular direction.
Maximality forces every symmetric element centralizing this subalgebra
to belong to it. Regularity gives the centralizer condition for the pair.
Equality of the split subalgebra and the direction determines the entire
coordinate system since the forward homeomorphism is Iwasawa multiplication.

For this pair `exp_neg_rho_le_sphericalXi` proves
\(e^{-\rho(H)}\leq \Xi(\exp H)\) on the closed positive chamber. Choose
a simultaneous eigenbasis of the nilpotent space. Each eigenform gives a
positive restricted root by `minimalIwasawa_root_of_eigenvector`. Apply
`normalizedSphericalXi_le_add` from the origin to the split vector
corresponding to \(H\). The normalized value at zero is one. Inversion
invariance of the spherical function and `minimalIwasawa_rho` give the
claimed bound with the half-sum of the pair.

## Control of length

`zeroChamber` intersects the closed positive chamber with the inverse
image of the Lie algebra of the zero group. This closed cone suffices for
the compact-split-compact decomposition of every element of the zero
group, since both compact factors lie there and membership of an
exponential is detected on the Lie algebra.

On this cone `simpleRootSum`, the unweighted sum of the simple roots,
is positive away from zero. Indeed their common kernel is the central
split space by `mem_centralSplitRange_iff_simpleRestrictedRoots`, and
its intersection with the Lie algebra of the zero group is zero for a
group of inner type. On the compact intersection with the unit sphere,
minimize the sum divided by \(1+\sigma(\exp H)\), taking any positive
constant for the empty intersection. Positive homogeneity of length
and linearity of the sum then give a constant \(\delta>0\) with
\(\delta\sigma(\exp H)\leq\sum_i\alpha_i(H)\) throughout the cone.
