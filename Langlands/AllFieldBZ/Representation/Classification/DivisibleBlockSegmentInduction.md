# Ordered coordinates for induction in consecutive segment blocks

For a segment of length \(m\) and cuspidal rank \(r\), write
\(q_i=N_i/r\) for the quotient of a divisible block size and
\(p_i=\sum_{j<i}q_j\). The lengths \(q_i\) are positive. Refining each
block into \(q_i\) blocks of size \(r\) gives the uniform shape of
the segment. The ordered flattening sends the local index \(j\) in
block \(i\) to \(p_i+j\).

The increasing list uses exponent \(p_i+j\). The decreasing list
uses \(m-1-(p_i+j)=(m-p_i-q_i)+(q_i-1-j)\). In each case the exponent
is the subsegment start plus the local exponent in the chosen order.
The representative of the subsegment base is the corresponding
determinant-power twist of the original base.

`nonempty_segmentInduced_iso_subsegments` applies
`orderedProductRegrouping` to identify induction of the flattened
family with induction of the blockwise products. The exponent
identity and `SmoothRep.twistTwistIso` identify each blockwise
product with the induction of the corresponding subsegment.
The equality \(q_i r=N_i\) gives the rank transport for this
isomorphism. The outer product functor combines the blockwise
isomorphisms. This uses normalized induction in stages as in
Bernstein–Zelevinsky (1977), §2.3(c), printed p. 446.
[Bernstein–Zelevinsky (1977)](https://www.numdam.org/item/ASENS_1977_4_10_4_441_0/)
