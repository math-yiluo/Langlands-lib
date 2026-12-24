# Maps between the diagram coordinates and a common root system

For the comparison of Mœglin–Waldspurger I.6.3(13), `geomTransport` and
`dualTransport` construct the two transports of positive coordinates
along given maps of the base complexes. The first goes to the common
root system. The second comes back from the common system and uses the
inverse index bijection.

The four evaluation formulas use the place of the individual coordinate.
On the geometric side they give the coroot raised to the multiplicity
and the norm root. On the dual side they give the inverse of the dual
norm root and the inverse of the dual coroot raised to the multiplicity.
In each case `onCopy` inverts the value on the second copy. On the
support the copy flag is false. On its complement `positive_copy`
recovers the flag from the place.

Assume that the chart preserves restrictions, that the gauges follow
the positive half with discarded rows isolated, and that the two
actions on cocharacters agree after restriction. `rootIndex` then
identifies the backward permutations and signs. The geometric scalar
action is required to agree with the field action, and the dual scalar
action is trivial. `GeometricEvaluations` and `DualEvaluations` ask for
compatibility of the base maps on the original roots of retained rows.
The proof passes to the chosen copies by the opposition identities of
the common evaluations, using preservation of inverses by the base maps.
