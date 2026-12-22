# Standard local Lie integrals in two presentations

This module supplies the measure comparison for a change of local model
in the ordinary splitting of Halleck-Dubé, Lemma 16.14 (16.2.2), p. 154.
It extends the change of representative in `LieSumData.ClassAutomorphism`
to different point groups and provides the coordinates used by
`LieDescentRow.Coordinates.integral`.

A `StandardChart` matches individual representatives by an equivariant
Lie algebra isomorphism followed by rational conjugation. The isomorphism
identifies the test lattices. The given group isomorphism takes a set of
ambient mass one to a measurable set of mass one. The conjugating element
may depend on the class and need not preserve the test lattice.

The conjugated group map identifies the stabilizers. The ambient Haar
measures correspond by the unit condition and right invariance of the
target Haar measure. For the stabilizers use the normalization on the
largest compact subgroups. Uniqueness of the compatible quotient measure
and right translation by the correcting element now prove `preserves`.
This gives the change of variables represented by $g \mapsto r\alpha(g)$.

`coordinates` uses this measure identity with a real linear equivalence
carrying the height measures and an agreement of the two sets of
vertices up to translation. Those last two conditions are inputs, and
the construction allows the lists of parabolic charts to differ.
