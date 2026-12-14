# Local Hecke integrals and the two-block packet pairing

`HasBlockSwapLocalHeckeScalar` is the hypothesis on the inducing section at
one finite place. For each standard Hecke operator and sufficiently large
real part of the spectral variable, the local orbit of the twisted section
at every adelic point is right spherical. Its integral against the operator
is the value at the identity times the standard scalar for the two moving
blocks. The local matrix is inserted at its place in the full adelic group.

`blockSwap_parameterTwist_central` proves that every twist on the centred
line of a split-component equivariant section is invariant under the ambient
positive split centre. Represent the central point by the top split component
and lift it to the parabolic. The first relative block parameter annihilates
the logarithmic height of this lift by membership in `relativeParameterSpace`.
The line is its complexification by
`realToComplexParameter_relativeBlockParameter_firstBlock`, so the exponential
factor in `centralTranslate_parameterTwist` is one.

`hasBlockSwapHeckePair_of_localHeckeScalar` assumes split equivariance,
the local integral hypothesis, and a spherical vector for the canonical
local action with the specified standard eigenvalues. Apply
`exists_canonicalHeckeSamples` for each operator. The adjoint equation holds
on the norm-one pullback by construction. For the forward equation,
`exists_canonicalSubgroup_mul_projection` factors each inserted point as a
positive central element times its norm-one projection. Central invariance
allows the same samples to compute the original integral. This gives
`HasBlockSwapHeckePair`, the compatibility used for two-block detection.
The calculation of the local integrals and nonvanishing of a packet pairing
are separate questions.
