# Finite trace compatibility and the Lie lattice volume

On the finite adelic scalar extension of the rational similitude Lie algebra,
`HasFiniteLieTraceNormalization` is the additive Haar normalization by the
regular trace pairing. A full integral Lie lattice has squared completed
volume equal to the inverse of its absolute trace Gram determinant. For a
finite-dimensional simple rational algebra this normalization exists by
nondegeneracy of the pairing and the additive lattice Haar normalization.
The Lie lattice at level one of any full order supplies the reference lattice.

The two realizations of the congruence Lie lattice, in the algebra and in the
Lie algebra, are linearly equivalent over \(\mathbb Z\). An integral basis
therefore computes the same regular-trace Gram determinant in both
realizations. The theorem
`HasFiniteLieTraceNormalization.finiteCongruenceTraceVolume_eq` rewrites the
trace-weighted squared group volume as the square of the ratio of the
congruence subgroup volume to the additive volume of the completed Lie lattice.

At a fixed full order, `AreFiniteCongruenceTraceCompatible.iff_volumeRatio_eq`
identifies the finite compatibility condition with equality of these group-to-Lie
volume ratios at every sufficiently divisible positive level. Squaring on
the extended nonnegative reals is injective.
