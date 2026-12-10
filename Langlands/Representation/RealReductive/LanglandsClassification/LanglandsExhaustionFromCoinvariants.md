# Langlands exhaustion from ordinary parabolic coinvariants

Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition, Chapter IV,
Lemma 3.4 and Corollary 4.7, printed pp. 82 and 85, gives the embedding
and quotient steps in the existence part of Theorem 4.11, printed p. 87.
The embedding uses a nonzero map out of the ordinary
nilradical coinvariants for the parabolic used in Frobenius reciprocity.
Here that parabolic is the opposite of the parabolic in the Langlands data.

`langlandsExhaustionFromCoinvariants` proves the exhaustion conclusion under
`ExtremalParabolicCoinvariantStatement`, basic induction, and the two scalar inputs for the
opposite integral. It uses `normalizedInductionSmoothComparison` for the
smooth comparison in Frobenius reciprocity and `oppositeInductionSubmodule`.
It pulls the covariant map back along the quotient projection. The projection
is surjective and sends the nilradical action to zero. Parabolic Frobenius
reciprocity gives an intertwiner into the opposite induction whose kernel
lies in the kernel of the pullback. This forces the intertwiner to be
nonzero, and irreducibility makes it injective. The opposite-induction
submodule theorem realizes the source as a Langlands quotient.
