# Transfer for the ordinary Arthur plane

`PadicPlane.Transfer` collects the comparisons used at the degree-two
Arthur parameter of the split odd group of rank one. The twisted chart
must have the same Haar normalization and matching tests as the transfer
data. Principal and endoscopic transfer must commute with the indicated
Aubert operators. On the endoscopic side we also require `PlaneTwists`
and compatibility of the transfer keys for the alignment constructed by
`LocalSystem.planeAlignment`. All these conditions refer to row
normalization.

`PadicPlane.transfer_application` specializes the argument of AGIKMS,
§5.4, pp. 102–103, to this case. It takes the local data and the `Below`
and `Early` hypotheses for the rank-one boundary. It also uses the
zero-dimensional even group identification, the rank-zero odd torus
condition, ordinary odd splittings, a Whittaker quotient on the twisted
chart, an occurrence bijection matching the other constituents of minimal
induction, and `Transfer`. The analytic transfer comparisons remain
hypotheses.

The proof extracts the tempered identities and multiplicity freedom at
the exchanged Deligne plane. Commutation with transfer gives the two
virtual identities. `PlaneComparison.distribution` reindexes the packet
sum by the occurrence bijection and computes the common sign by rank
parity. `PlaneRows.relations` applies this computation to the main group
and to both ordered factors. Exactly one factor has degree two and sign
minus one. The other has degree zero and sign plus one. The Whittaker and
Borel calculation gives the same minus sign for the twisted trace against
the alternating cut sum.

The conclusions include both character relations in row and point
normalization, `ArthurTrace`, multiplicity freedom and the prescribed
pairing on the same packet, and the signed twisted trace formula. The
change of normalization uses `localIndex`.
