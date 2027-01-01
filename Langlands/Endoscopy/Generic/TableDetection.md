# Detecting a generic member on a packet table

`TableDetectionStatement` applies `PrincipalDetectionStatement` to the actual
trace in a principal character relation and the connected family of a
`ClassicalPacket`. It is a sufficient condition for the finite singleton step
of AGIKMS, Appendix D.1, derived from the table comparison and the ordinary
regular coefficient formula.

`TableDetection` specifies a `TableChart` and a label-preserving bijection on
full occurrences for the chosen Whittaker datum. The twisted distribution uses
the extension operator and Haar measure of the given table, with tests moved
along a topological group isomorphism. The connected tests come from a scaled
ordinary germ chart. In even orthogonal type they are projected by the outer
average, for which `OuterCompatible` is required. `Orbital` supplies the
separated regular orbital measures. `AtOrbit` supplies support isolation,
Whittaker lattices and **individual** multiplicity at most one for the given
subgroup and character. This last condition allows all the Whittaker spaces
to be zero.

The two transfer inputs refer to the projected principal relation. Adjoint
differences match zero in the tail, transitively on regular orbits. At
arbitrarily high levels a nonzero twisted trace has a match in a fixed finite
family of projected chart tests, with the relative bound of `Detects`.
Neither a source germ expansion nor a Fourier transfer normalization occurs
in this criterion. Constructing the bounded matches and ordinary data remains
a separate mathematical problem.

Given the table presentation, temperedness and ECR1, the conclusion for any
packet size is existence of a member with nonzero Whittaker space. For a
singleton it also gives `UnitMultiplicity` and `GenericAt`, including the
pairing for the specified datum. No uniqueness across a larger packet is
asserted.
