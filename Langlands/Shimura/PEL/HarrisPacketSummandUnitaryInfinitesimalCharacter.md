# Infinitesimal character on the unitary Harris pair

The map `harrisPacketUnitaryEnvelopingInclusion` is induced by the
unitary Lie inclusion in the actual archimedean pair. Its image of a
central element is central in the similitude enveloping algebra. To see
this, write any Lie algebra element as the sum of an included unitary
element and a multiple of the split scalar generator. The image of a
central element commutes with the first summand by functoriality and
with the second because the split scalar is central. Commutation with
these Lie generators implies commutation with the enveloping algebra.

The theorem `harrisPacketSummandUnitaryDualInfinitesimalCharacter`
applies this fact to a stable subspace \(S\) of the compact-finite
vectors of a Harris representation. For each central element of the
unitary enveloping algebra, lift it along the inclusion and evaluate
the packet's dual infinitesimal character there. The extension of a
restricted Lie action to the enveloping algebra is the restriction
of the extended action, since both maps agree on Lie generators.
The inclusion of \(S\) intertwines the extended actions, so the scalar
on the full compact-finite space is also the scalar on \(S\).
The other action is the negative transpose of the restricted
coefficient Lie action. Thus both act by the same scalar on each
central element.

This comparison is derived from the Harris split central
decomposition and the universal property of the enveloping algebra.
The resulting dual infinitesimal character is the character condition
in Borel–Wallach, *Continuous cohomology, discrete subgroups, and
representations of reductive groups*, 2nd ed. (2000), Theorem II.5.3.
