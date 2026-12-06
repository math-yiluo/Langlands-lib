# Compensated determinant twists of the two trace sums for cyclic induction

The determinant-twist argument of Henniart–Herb, *Automorphic induction for
GL(n) (over local non-archimedean fields)* (1995), Proposition 4.5(b), applies
termwise to the two trace sums in the comparison of §8.10.
`CyclicInductionFibreCompensatedTwistStatement` fixes Haar measures on the two
local groups and assumes a common sum for every regularly supported matching
pair. For a continuous character `χ` of `Fˣ`, it gives the common-sum identity
for the lower family twisted by `χ ∘ det` and the upper family twisted by
`χ ∘ N_{E/F} ∘ det`. The coefficients and the lower intertwining maps are the
original ones. The index types need no finiteness hypothesis.

The proof uses local constancy of the determinant characters to obtain
admissibility of the twists and to weight both Schwartz–Bruhat tests.
Multiplication by either weight preserves the regular support condition.
`AreKappaMatching.mul_det` preserves matching because the determinant after
restriction of scalars is the norm of the upper determinant. The scalar
character commutes with each lower linear map, so the same map intertwines the
twisted action. The ordinary and twisted distribution identities in
`CyclicInductionTwistLiftProof` identify each term for a twisted representation
with the corresponding term for an original representation evaluated at the
weighted test. Both `HasSum` conclusions then follow with the common value for
the weighted pair.
