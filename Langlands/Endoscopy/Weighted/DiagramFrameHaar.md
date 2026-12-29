# Haar transport in a matching frame

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §2.1
p. 122, fixes Haar measures on the maximal tori of the endoscopic
Levi. Section 2.8 p. 127 transfers the measure through the differential
of the diagram and local exponentials. Section 3.3 p. 137 uses the
same initial choices for the endoscopic groups.

`DiagramFrame.fixedHaar` constructs the fixed torus measure together
with its local comparison on rational points. Write \(W\) for the connected fixed torus, \(U\) for the
quotient torus and \(f:W\to U\) for the composite of the inclusion
with the quotient. Given any Haar measure on \(U(F)\), a unique Haar
measure on \(W(F)\) matches it locally along \(f\), by
`DiagramFrame.haar_transport`. Among Haar measures
this condition is equivalent to equality of the masses of the positive
subgroups. `fixedHaar_mass` gives this equality for the constructed
measure. Here a point is positive if its successive \(p^i\)-th
powers tend to the identity, with \(p\) the residue characteristic.

Indeed `DiagramFrame.positive_bijOn` applies the [norm
inverse](DiagramFixedIsogeny.md) with the tame period \(n\) from
the diagram origin. Both composites are the \(n\)-th power. Both
maps are continuous, so they preserve positivity. The \(n\)-th
power is bijective on the two pro-\(p\) subgroups. This proves
injectivity and surjectivity of the restriction of \(f\).
These subgroups are compact open, so the local Haar transport theorem
gives existence and uniqueness and allows testing on this pair of
subgroups.

The result uses `MatchesHaar` on the group side. Identifying a given
Lie normalization with this local transport requires compatibility
of the local exponential charts. The inverse differential and the
lifting of exponential coordinates are described in
[DiagramFrameLogarithm](DiagramFrameLogarithm.md).
