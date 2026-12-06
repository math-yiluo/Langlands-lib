# Restriction of a Harris Hilbert realization to the norm-one group

Assume \(3\le n\) or that there is a real place other than
`C.distinguished`. In this range the real multiplier \(\nu\) is positive,
so the Library's slice \(\nu^2=1\) is the group \(\nu=1\) used by Kottwitz.
The signature unitary product gives its matrix chart and matrix stabilizer.
See Section 1 of Kottwitz's *On the λ-adic representations associated to some
simple Shimura varieties* (1992), printed pp. 654–655 (PDF pp. 2–3).
The inverse real matrix chart takes the skew real matrix directions to the
kernel of the multiplier differential. Complexifying such a direction
agrees with its image under the inclusion of the norm-one Lie algebra.

`HarrisNormOneRealRepresentationRestrictionStatement` gives a
`NormOneRealRepresentation` realizing the restriction to \(\nu^2=1\) of a
full Hilbert action with continuous central character. `RealRepresentation.restrictNormOne`
uses the original Hilbert space. At a fixed central character the full
action is the scalar extension of its norm-one restriction. This gives
topological irreducibility of the restricted action and equality of the two
finite-vector submodules.

For admissibility the proof extends any finite-dimensional continuous test
representation of the norm-one matrix stabilizer by the same positive scalar
character as the Hilbert action. Every norm-one intertwiner satisfies the
full intertwining equations for this test representation, so the full
admissibility condition bounds the dimension of the norm-one intertwiner
space. The restricted Harish-Chandra module acts on the common finite-vector
space. The chart sends the actual exponential of each multiplier-zero
direction to its unitary matrix exponential, so the full norm derivative
restricts to the stipulated norm-one derivative.
