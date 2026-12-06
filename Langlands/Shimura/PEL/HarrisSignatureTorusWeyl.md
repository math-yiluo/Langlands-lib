# The diagonal torus normalizer for the Harris signatures

The involution `harrisArchimedeanInvolution n I d` is the signature adjoint
in each factor, with positive rank `n - 1` at `d` and `n` at every other
place. The subgroup `harrisDiagonalTorus n d` consists of unitary points
diagonal in each factor.

The equivalence `harrisSignatureProductEquiv` restricts the topological product
equivalence for units to the signature unitary groups. Both the unitary equation
and the matrix of the inverse map are coordinatewise. The equivalence transports
the torus to the product of the individual diagonal tori. Testing conjugation on a torus element supported
in one factor shows that a normalizer element belongs to the normalizer in
every factor. Conversely, normalizing every factor suffices to normalize
the torus in the product. Applying the coordinate permutation homomorphism
in every factor gives `harrisNormalizerPermutation`.

For `0 < n`, the image of this homomorphism is
`harrisSignatureWeylSubgroup d hn`. Indeed, in each factor the image consists
of exactly the permutations that preserve the signature blocks. The kernel
is the diagonal Harris torus inside the normalizer. The quotient by this
kernel gives `harrisDiagonalWeylEquiv`, which identifies the real torus
normalizer quotient with the permutation subgroup used in
`HarrisKottwitzWeylQuotient`.

The signature product comes from Kottwitz, *On the λ-adic representations
associated to some simple Shimura varieties*, Invent. Math. 108 (1992), §1,
printed p. 655. The use of Weyl cosets appears in §3, printed p. 659. The
normalizer identification here is derived from the signature matrix
calculation in `SignatureTorusWeyl`. [Original article](https://doi.org/10.1007/BF02100620)
