# The discrepancy of Galois transport

Consider Galois elements realizing the same tame operator. On the graph of the torus, `transport_torus` proves exact compatibility. On each coroot column, realization gives the same new label on both sides, and the equivariance theorem for leading-term transfer gives the matching new coefficients. Column induction proves the result on the full source torus.

In `transport_lift` the two Galois transforms of a reflection lift use the same new label and multipliers with the same nonzero residue in the same graded piece. Comparing the transferred source multiplier with the target multiplier therefore gives a principal unit. Cancel the common reflection lift to identify the discrepancy with that principal unit on the corresponding coroot.

The discrepancy on products is obtained by conjugating the second discrepancy by the first transported image and multiplying by the first discrepancy. The target principal-unit subgroup is normalized by every comparison value. This proves closure under products and, by conjugating the inverse discrepancy, under inverses. Induction on the graph gives both Galois stability of the source subgroup and membership of the discrepancy in the principal-unit subgroup. A separate induction shows that both sides are fixed by wild inertia, since the tame torus coordinates and the reflection lifts are fixed.
