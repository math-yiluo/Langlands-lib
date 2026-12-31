# Transport of relative weights across a wall

For two blocks at a common regular parameter, `FaceTransportStatement`
assumes the identities `WallTransport` of `ParabolicTransport` and that the
test endomorphisms correspond by the transport map at zero displacement.
It asserts equality of the two traced chamber weights relative to **every**
face $Q$. For a chamber $P$ in the Levi root arrangement of $Q$, the
operator in this relative weight is the original one at $Q\cup P$.
The denominator is the theta factor for $P$ in the Levi arrangement.
There is no incidence condition on $Q$ and the wall crossed by the base.

This is an internal extension of the single-wall calculation in
`ChangeParabolicReductionProof` for use with the face terms in
`RationalDescentStatement`. The underlying idea is to restrict both the
original chamber germ and the germ measuring the positive side of the wall
to the Levi arrangement. Each has a bounded weighted sum near zero on the
regular set. This allows the vanishing first-order error of the half-shift
calculation to be discarded even in the relative weight.
