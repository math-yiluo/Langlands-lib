# The rank of the nearby stalk at the Fourier target infinity

Fix a finite field `k`, a prime `ℓ` different from its characteristic,
an additive character `ψ` of `k` with values in `ℚ̄_ℓ`, and a bounded
constructible complex `K` on the affine line.
`finite_finrank_infiniteFourierNearbyStalk` computes, degree by degree,
the coefficient cohomology of the nearby stalk of the compactified
Fourier transform of `K` at the target infinity. It is finite and has the
dimension of the geometric generic stalk of the affine transform in
the same degree.

This is the dimension comparison behind the count in Laumon (1987),
(2.5.4), printed p. 167. There Laumon compares the generic rank given by
Proposition (2.3.1.1)(i), printed p. 158, with the stationary-phase
decomposition of Proposition (2.3.3.1)(iii), printed p. 161. The proof of
(2.3.3.1) on the same page computes the geometric generic stalk of the
transform at infinity from nearby cycles.

The proof applies `identityTraitNearbySectionsIso` on the target trait
and uses `infiniteFourierGenericRestrictionIso` to pass to the affine
transform on the geometric generic fibre. Passing from the separable
closure to its algebraic closure preserves the derived coefficient
sections by the strictly henselian sections comparison. The
algebraically closed point lies over the generic point of the affine
line because its map factors through the punctured target trait.
The coefficient sections comparison computes the cohomology
dimensions there, and the geometric stalk dimension of a
constructible cohomology sheaf depends only on the underlying point.

`genericRank_eq_neg_infiniteFourierNearbyStalk_finrank` applies this
comparison to the alternating sum. If the nearby stalk has cohomology
only in degree \(−1\), the signed generic rank of the affine transform
is minus the dimension of that cohomology.
