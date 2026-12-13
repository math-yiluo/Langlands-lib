# Irreducibility rules out linked segment heads

`irreducibleSegmentHeadProductUnlinked` proves the necessary condition by
applying the covered two-segment theorem to a one-fold cover. The roots of
unity of order dividing one form a trivial group. Hence the Hilbert pairing
satisfies the Steinberg relation, and `KPSplitSteinbergDatum.nonempty`
supplies compatible data in every rank. The coefficient character is faithful.

For the two-factor argument, `liftDatum` realizes each ordinary segment by
`OrderOneSegmentRealization.nonempty`. Replacing the list of ordinary segments
by their equal transports keeps the chosen blocks and the degree sum. By
`orderOneMultisegment_realize` the normalized product is the ordinary transport
of an induced genuine product. Its factors are the lifts of the given heads,
so `orderOneCuspidalHead_lift` makes this a product of segment cosocles.
Irreducibility transports back to the genuine product.

If the ordinary segments were linked, one would precede the other. The
one-fold precedence comparison and symmetry of weak linkage would give weak
linkage of the covered segments. The two-segment length formula for cosocle
products gives length two, whereas irreducibility gives length one.
This proves the first part of `IrreducibleSegmentHeadPairs`.

For the second part, form the reversed product with the same central character
and apply `kpIrreducibleProductCommutation`. Transport its isomorphism to the
linear group and identify the reversed factors with the original heads in
reverse order by `orderOneLinearRoundTrip`. Reversal of two positions is the
adjacent transposition. Finally `IrreducibleSegmentHeadPairs.unlinked` uses
adjacent swaps and irreducibility of consecutive subproducts to pass from
the two-factor result to arbitrary lists.
