# Uniqueness and functoriality of based transport

`basedTransport_spec` proves [the transport statement](BasedTransport.md).
Alignment of the split tori and bases by an inner postcomposition gives a
witness for `InducesBased`. The condition is unchanged on replacing the
original isomorphism by an inner equivalent one. Witnesses compose by
composing their torus squares and inverting the composite on characters.
They also invert, since the inverse torus map satisfies the reversed square
and the inverse weight isomorphism is pullback along the original torus map.

For a locally inner automorphism the adjusted automorphism is still locally
inner. The inner Weyl criterion puts its induced root automorphism in the
Weyl group. It also preserves the base, hence it is the identity by
`SplitPinning.eq_one_of_weyl_of_based`. Apply this observation to one
witness followed by the inverse of a second witness for the same map.
The two weight maps agree, so the root datum equivalences agree. Applying
uniqueness to the composite witness gives the composition law.

For Galois compatibility, the inner equivalence between the adjusted
isomorphism and the original one pulls back along each field automorphism.
Transitivity transfers `InnerGalois` to the adjusted isomorphism.
`InnerFormStarForward.starAction_intertwine` now applies to its torus
square, weight formula and simple support condition.
