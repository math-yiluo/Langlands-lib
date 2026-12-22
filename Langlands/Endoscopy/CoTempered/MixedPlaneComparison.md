# The mixed scalar equation with an inner plane packet

This is a variant of the argument for Lemma 7.6.2 in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, §7.6,
pp. 135–138. It uses the inner packet supplied by `MixedPlane` and the
same marked occurrence throughout the scalar calculation.

`MixedPlane.Same` specifies the additional data for a block of good type.
It includes the three normalizations of the crossing, the diagonal rank
comparison, the element moved to the full flip and its erased coordinate,
and the comparison of the two packet labels by duality. One base occurrence
must give the residual head. The signs at the erased coordinate have to
agree with the generators of the derivative system, and every inner
occurrence giving the marked ambient head must have derivative label $τ$.
These are hypotheses about the particular packets and normalizations.

`Same.comparison` uses `MixedPlane.action` to find the dual occurrence
and the inner occurrence mapping to its head. The dual occurrence has
multiplicity one, so `mixedSign` computes the limit of the corrected
crossing quotient there. `mixedRank` identifies the correction. Transport
of the two representations across their dimension equalities identifies
the quotient. Finally the head sign, erasure and label hypotheses replace
the denominator by the derivative value. The numerator is the sign of
the original marked occurrence on the smaller group at the full flip.

`equation` transports the scalar equation from the smaller mixed member
to the initial one, assuming realization of the induction, the smaller
packet facts, the gamma expansion and the indicated identifications of
blocks, types, residual members and generators. For good type it requires
the data above. The summand formula identifies the numerator with the
ambient value, whose square is one by pairing. `mixedShift` then applies.
For the other type both component generators are absent. If the two Weil
labels coincide, equality of length parities would force good type by the
chain membership at its lower end. This gives the parity implication for
`mixedOpposite`, which transports the equation in this case.
