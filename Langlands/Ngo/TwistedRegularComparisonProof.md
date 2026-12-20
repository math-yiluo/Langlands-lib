# Transport in frames and on the regular open

`twistedRegularComparison` proves `TwistedRegularComparisonStatement`.
First prove the conjugation formula on tests with a transporter. It can be
checked in a frame since the torsor of frames has local sections. Translate
the test Lie point, the stabilizing group element and the transporter into
split coordinates. The section retraction and adjoint action are compatible
with these coordinates. Thus `sectionAt_conjugate` applies to the split
comparison and the hypothesis of agreement in every frame gives the desired
equality for the twisted comparison.

The twisted orbit is a smooth surjection onto the regular open. Its source
is affine over the base and its target separated there, giving the required
quasi-compactness. The twisted section stabilizer is commutative by
`twistedCentralizerStructure`. Apply `sectionStabilizerComparison` with the
identity base change to deduce smoothness and commutativity of the universal
stabilizer on the regular open. Finally `SectionPoint.extension_of_conjugate`
identifies the restriction of the homomorphism with the canonical transport
isomorphism, using the formula just proved.
