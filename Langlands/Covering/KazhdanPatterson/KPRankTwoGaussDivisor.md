# The intertwining divisor in rank two

`gaussDivisorIdentity` specializes the simple-root identity of Kazhdan and
Patterson, *Metaplectic forms*, §II.1, to the cover used for the Gauss
series. Every increasing pair of indices in rank two is adjacent. On the
corresponding divisor the normalized transposition fixes the flat value by
`kpNormalizedIntertwiningSimpleDivisor`. The identity permutation also fixes
it by `one_flatValue`, using the one given root character. These are all the
permutations, so right multiplication by the reflection preserves the value
for every Weyl element.

`gaussScalarHolomorphy` passes this equality to the continued coefficients
and applies `kpIntertwiningDivisorPairingProperties_of_inputs`. Its condition
on triples of increasing indices is vacuous. Restricting the resulting
cancellation to compact-finite sections gives the last input to the
normalized constant term argument. Together with the continued expansion,
holomorphy of normalized intertwiners and the constant term principle this
gives normalized holomorphy at each group element for the cover with
\(c=0\).
