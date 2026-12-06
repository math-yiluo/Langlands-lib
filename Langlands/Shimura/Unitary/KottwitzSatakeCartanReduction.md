# Reduction of the normalized Satake isomorphism to a Cartan datum

`dominantFixedCocharacters` is the set of cocharacters whose coordinates are
dominant for the upper triangular Borel and which are fixed under the indicated
CM permutation. A function in `rationalSatakeImage` is determined by its values
on this set for the corresponding power of Frobenius. It vanishes off the fixed
cocharacters, and the relative Weyl group carries each fixed cocharacter to a
dominant one.

`isSatakeIsomorphism_of_cartanDatum` takes a Cartan datum with this dominant set
and an inclusion of the normalized transform into `rationalSatakeImage`. The ring
homomorphism gives the unit and product identities. To prove injectivity, the
proof cancels the nonzero normalization factors, reads the equal rational
coefficients as equality of the unnormalized transforms, and applies
`CartanDatum.satake_injective`.

For surjectivity, the proof chooses an unweighted rational coefficient for each
dominant value in the desired image. Nonzero weights ensure that the resulting
family has support in the restriction of the given function's finite support.
`CartanDatum.dominantCoefficients_surjective` realizes the family by a Hecke
element. The normalized transform of that element agrees with the given function
on the dominant set, so both functions agree everywhere by the support and
invariance conditions. This implements the triangular part of Cartier's Satake
argument in *Representations of \(p\)-adic groups: a survey*, Corvallis Part I
(1979), §4.2.
