# A uniform choice of measure in adjacent ranks

`AdjacentNormalization` packages a measure on the rank-\(n\) unipotent quotient and a factor for the rank-\(n+1\) normalized last-row integral. The measure is positive on nonempty open sets and finite on compacts. It realizes the standard Kirillov pairing simultaneously for all the normalized supercuspidals in `UniformStandardKirillovPairingNormalization`. The forward integral uses the canonical JPSS quotient and the unipotent Haar measure compatible with `rectangularExchangePivotHaar`.

`exists_adjacentNormalization` assumes additive conductor zero. Its construction begins with a right invariant smaller measure and a forward factor. For \(n\ge1\), `exists_uniformPrincipalOrbitMass` and `hasAdjacentForwardFactor_succ` provide the factor for the canonical smaller quotient.

When \(n=0\), the starting measure is a unit point mass. In rank one the last row determines the matrix. The image description of the last-row box thus restricts the integral to the principal orbit, where right invariance determines both function values from the identity. The determinant has norm one. The quotient orbit mass formula `orbit_measure` gives the mass of the level divided by the total mass of the trivial upper unipotent. By `equalRankPrincipalLevel_measureReal` the first mass cancels the last-row normalization. This proves `hasAdjacentForwardFactor_zero` with the reciprocal unipotent mass.

In both cases `exists_uniformStandardKirillovPairingNormalization` supplies a common positive rescaling of the smaller measure. The scaling lemma for `HasAdjacentForwardFactor` divides the factor by the same scalar, before any choice of representations.
