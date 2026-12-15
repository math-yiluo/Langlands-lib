# Two-block descent for the cyclic unit identity

`KPCyclicTwoBlockUnit` is the unit version of the two-block argument in
`Langlands.BaseChange.CyclicInductionTwoBlock`. For a cyclic extension of
$p$-adic fields with equal absolute ramification indices, fix a cyclic generator,
a character with kernel the norm subgroup, a basis, and unit eigenvectors with
the prescribed signs in the total inducing rank and both block ranks. Suppose
the restriction of the Levi element is regular semisimple. Matching of the two
pairs of spherical units in the smaller ranks implies matching of the spherical
units at the Levi embedding. The statement uses the given-rank coordinates of
`KappaMatchAtRank` and the spherical Haar measures.

The theorem `kpCyclicTwoBlockUnit` takes the equality of the sum of the two
target ranks with the total target rank explicitly. This equality follows by
multiplying the source rank identity by the field degree and using the specified
rank equalities.

## Proof

The general descent theorem assumes matching on every spherical test in each
block. To use only unit matching, `unitConstantTerm` first gives a one-term
expansion of the normalized constant term of the unit. Start with an arbitrary
finite expansion and evaluate it at any pair of Satake characters. The
constant-term evaluation formula gives the value of the large unit at the
concatenated parameters, hence one. Separation of finite product sums by
Satake characters, as in `SphericalConstantTermCyclicInduction`, identifies the
expansion with the product of the two units.

The rest specializes the argument of `cyclicInductionTwoBlockAt`. Choose
centralizer Haar measures for the inducing blocks and push them to the target
centralizers by restriction. Compatible quotient measures then permit use of
the two given identities. For the total centralizers, `cyclicInductionLeviHaar`
identifies the two product measures under restriction. The common-centralizer
condition therefore gives the same change of Haar scale on both sides.
Ordinary and determinant-weighted orbital descent with the one-term expansion
now give products of the smaller orbital integrals. Finally
`cyclicInductionLeviTransfer` combines their transfer factors with the two
relative discriminants, proving the asserted identity.
