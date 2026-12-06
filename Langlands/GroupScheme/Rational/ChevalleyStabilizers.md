# Galois stabilizers of root points

This module computes the action on coordinate-one root points used in Kaletha
and Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §2.9(c), Lemma 2.9.14.
It applies to a Chevalley system refining the given Galois-compatible pinning.

At a simple root the pinned point is fixed by the root stabilizer. This also
holds for its inverse, so the coordinate-one point of the refining system is
fixed. At an adjacent block sum, the proof uses the commutator of the two pinned
simple-root points. In the block matrices of \(SL_3\) the commutator of
\(1+sE_{01}\) and \(1+tE_{12}\) is \(1+stE_{02}\), as verified by multiplying
matrices. Under the adjacent-pair homomorphism, the corner transvection at
parameter one is the conjugate of the second pinned simple-root point by the
inverse Weyl matrix of the first. Its image in the group equals conjugation by
the first pinned Tits lift. The Chevalley condition then identifies the
commutator with the point at the sum up to inversion. Fixing both summands
fixes the commutator, and exchanging them inverts it. These equalities also
give the prescribed action on the coordinate-one point of the refining system.

For any positive root the height descent in `ChevalleyOrbitDescent` supplies a
Galois-fixed Tits lift carrying the root to one of these two cases. Conjugation
by the lift commutes with the Galois action, preserves the root-point sign
classes, and transports conjugate decompositions and the fixed-summand test.
This proves `GaloisCompatiblePinningData.unitPoint_stabilizer_sign` for positive
roots. For opposite roots the unique opposite factor pair consists of two
copies of the inverse coordinate-one point at the opposite root. Transporting
the pair therefore propagates a signed transport equality to the opposite root
with the same sign. Negation preserves conjugate decompositions and commutes
with the Galois root permutation, giving the stabilizer formula at negative
roots as well.
