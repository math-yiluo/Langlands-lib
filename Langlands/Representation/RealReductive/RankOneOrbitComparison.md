# Comparison on a closed discriminant orbit

`rankOneOrbitComparison` compares a right-invariant measure on a left quotient with the discriminant measure on the corresponding orbit in $\mathbb R\times\mathbb C$. This is an adaptation of the arguments in `HarrisShelstadRankOneOrbitQuotient` and `HarrisShelstadRankOneQuotientMeasure` to a continuous linear action with the same orbit and quadratic form.

For the stabilizer $H$ of $p$, the map $Hg\mapsto g^{-1}p$ identifies the quotient with the orbit. Indeed it is continuous and bijective, and the open mapping theorem for the action applies because the group is locally compact and second countable and the orbit is closed in a finite-dimensional space. Thus the map into the ambient space is a closed embedding.

Preservation of the discriminant forces absolute determinant one by the bilinear form calculation in `HarrisShelstadRankOneAdjointMeasure`. The linear change of variables therefore preserves volume, so `harrisShelstadRankOneFiberInvariance` gives invariance on the given fiber. Pulling that measure back through the embedding gives a measure finite on compact sets, nonzero by the orbit mass hypothesis. Right translation by $g$ on the quotient corresponds to the linear action of $g^{-1}$, proving right invariance of the pullback.

The closed embedding gives regularity for both quotient measures via metrizability, local compactness and sigma compactness. The stabilizer is closed and commutative, so its Haar measure is also right invariant. The uniqueness theorem `exists_pos_smul_eq_of_rightInvariant_quotient` now gives a positive scalar. Pushing forward the pullback restricts the fiber measure to the orbit, giving the integral identity for every continuous test with the same scalar.
