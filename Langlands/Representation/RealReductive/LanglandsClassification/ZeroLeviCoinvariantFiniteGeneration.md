# Finite generation of scalar parabolic coinvariants over the zero Levi

Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition, Chapter IV,
Lemma 3.4, passes from a parabolic exponent to an irreducible quotient
with a specified split action. `GKModule.splitCharacterCoinvariantFiniteGeneration`
gives finite generation for the scalar quotient in this construction.

The proof takes a finite basis of the compact orbit span of a nonzero
vector. It pulls back the zero Levi enveloping span of the basis images to
the original module. The pullback is stable under the parabolic directions
in the complement of the compact Lie algebra. The nilradical kills the
quotient and the split Lie algebra acts by the specified scalars.

The vectors that stay in this pullback under every word of compact Lie
operators form a Lie-stable subspace. This follows by commuting a compact
operator past one Lie operator at a time and using the decomposition into
compact and parabolic directions. The compact orbit span lies in this
subspace by the tangent condition. Taking the vectors whose full compact
orbit lies in the subspace gives a jointly stable subspace containing the
nonzero generator. Irreducibility then shows that the images of the basis
generate the scalar quotient.
