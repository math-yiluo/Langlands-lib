# The lift of dilation on an outer form

`twistedCentralizerDilation` proves the outer form of the compatibility in
Ngô §2.2.3. Since Lie dilation commutes with the adjoint action,
`stabilizerScaling` lifts it uniquely to the universal stabilizer by fixing
the group coordinate. The resulting cartesian squares give equality of
fibre dimensions. For the invariance of the two opens, restrict to étale
frames and use `lieLocusDilation` on the split coordinates.

Take the unique extending comparison from `twistedCentralizerUniqueness`.
The orbit is schematically dominant by descent through frames. Smoothness
of the section group gives flatness. Equivariance of the comparison and
of the characteristic map now gives the hypotheses of `sectionScaling`,
which yields the unique compatible action on the section group.

For the explicit formula, `IsSectionScaling.conjugate` takes a translating
scalar and any group element carrying the translated section point to the
new section point. Evaluate the comparison at the original section, where
it is inclusion. Simultaneous dilation leaves this value unchanged. Moving
the translated point by the given group element conjugates this value,
and evaluation is again inclusion at the new section. For a square scalar,
`KostantPair.square` gives exactly the required transporter by evaluating
the principal cocharacter.
