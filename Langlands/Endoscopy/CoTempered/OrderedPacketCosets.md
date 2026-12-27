# Comparing the normalized operators on single cosets

`OrderedPacketCosetsStatement` specializes the opposite induction calculation
to the full sign changes on two presentations and a specified pair of residual
classes. It is an internal step towards the one-block test in `OrderedPairTests`.
It applies to any such pair in an opposite position.

Let \(Y,\tau\) denote the two inducing coefficients and \(D\) the position.
Write \(I,J\) for induction and opposite induction in its rational coordinates.
Regard \(Y\) as a representation of the second Levi by pullback along `D.k`.
The first hypothesis on these coefficients is `OrderedPacketDual.Detects`,
the existence of a nonzero intertwiner from the Levi Aubert image of this
pullback to \(\tau\).

For every identification \(v\) of that image with \(\tau\),
`translatedIso` gives the corresponding identification for the two Weyl
translates. It applies the Levi Aubert action to the first extension, then
uses \(v\), then the inverse of the second extension. Both extensions are
those supplied with the normalized operators.

`CosetTest` uses each pair of section comparisons and each such \(v\).
It transports the first normalized map into the \(I\) model, takes its
Aubert image, and uses the opposite induction isomorphism at both ends
with \(v\) and `translatedIso`. The second normalized map is transported
directly into the \(J\) model. Both now go from \(J(\tau)\) to the opposite
induction of the translated coefficient. `OrderedCosets.Pair` requires
intertwining families for these two maps with the correct central values
and weak continuity at the identity on single double cosets.

Assuming the stated results on packet duality, section comparisons,
twists, flat sections and double cosets, the two hypotheses imply `FlatTest`
for the original packet maps. This conclusion uses the specified rational
Aubert comparison. The nonzero Levi map and the operator families remain
inputs.
