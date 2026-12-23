# Recovery at the split-plane endpoint

The Jacquet ascent of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets of classical
groups*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
§7.4, pp. 129–131, uses the string of negative derivatives in Appendix C.5,
pp. 177–178. Here the remaining parameter is empty and the GL Arthur
length is one. `JacquetEndpoint.boundary` derives the segment inclusion
in `JacquetEndpoint.Boundary` using the negative string at the derivative
itself. This construction is internal to the packet-table formulation.

`degree_zero` uses the empty list of labelled blocks and the absence of
bad blocks to compute the standard degree. `wholeTarget` takes the identity
parabolic at the transposed derivative key. Its residual key is that same
key. Its assigned Aubert row returns to the original tempered derivative,
by `JacquetPreimage.original`. Both sets of block indices are empty by the
degree formula and positivity of the dimensions, so the block equivalence,
generator compatibility and trace conditions follow. This gives the actual
assigned occurrence without a one-block presentation of a smaller ambient
packet.

`Packed` records the cuspidal label, action, standard module and packing at
that target, and the same-type comparison from `JacquetZero` when needed.
It allows an arbitrary remainder in the standard module. The theorem
assumes this data on the identity presentation, the assignment, induction
rules, original infinitesimal identity and outside vanishing. It also takes
the successful ascent and the two endpoint equalities. `chain` forces
$d=t=2$, hence there are no steps above the bottom order $m$.
`Packing.recoveryA` and uniqueness of the standard data give the original
multisegment as the sum of the remainder and the removed string. This
proves the inclusion needed for `Boundary.lift`. The ordinary line label
and the original infinitesimal identity supply `JacquetBasisA.ofFamily`.
The exhaustion of the remainder in the lift is a separate degree argument.
