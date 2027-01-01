# Transport of standard operators across one oriented wall

The comparison uses the integral convention of J.-L. Waldspurger, *La formule
des traces locale tordue*, arXiv:1205.1100v2, §1.9, p. 21, and the forward and
return displacements of §2.7, p. 39.

`adjacentTransport` proves `AdjacentTransportStatement` by supplying three
operator identities to `adjacentTransportReduction`. The result gives wall
transport on a dense set of common regular parameters. At each such parameter
the same transport works for every test function.

The reduction in `StandardOperatorLawsProof` first changes coordinates between
the full fixed spaces. For each distance-additive triple, `standardComposition`
in `StandardCompositionProof` compares the composite with the direct arrow
by a nonzero constant. This constant may depend on the quotient measures but
is independent of the parameter, so it cancels in the ratios. The wall relation
for the given data and the self-arrow calculation make the ratios constant on
small slices parallel to the wall. Restricting to a normalized transverse line
gives the wall witness.

For each regular parameter, `standardReturn` in `StandardReturnProof`
transports the return product to a single endomorphism of the destination
space. This endomorphism works for both arrows at every other regular
parameter, in particular at the half displacement.
This gives the required order of factors on each side of the wall without a
scalarity assumption on a reducible inducing representation.

The action identity follows by applying `standardActionReduction` from
`StandardActionProof` to `twistedRadicalQuotient` from
`TwistedRadicalQuotientProof`. In the standard integral the quotient change
of variables multiplies the measure by the target half-modulus divided by
the source half-modulus. This converts the source factor into the target
factor. Common finite sums for the two averaged actions
and analytic continuation give the intertwining identity on the specified
regular set. The same forward operator at zero displacement therefore supplies
the integrated action comparison for the wall witness.
