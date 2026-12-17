# Integral powers of a packet sum

This is a version of the multiplicity argument of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Lemma C.3.1,
using the positive cone calculation for Lemma C.2.2 in
`Packet.CuspidalDerivative`. All labels lie in a common ambient set.
`DerivativeRank.rawPacket` sums the natural basis vectors of the source
packet, with one term per occurrence. `rawPacket_apply` recovers a
coordinate of the undivided power by multiplying the corresponding sum
of complex derivative coefficients by the factorial.

Suppose the twisted Jacquet diagram reads all ambient labels at order
$k+1$. `TwistedJacquet.raw_above` clears the factorial after applying
`stable_above`. The resulting equality is in natural multiplicities, so
every source occurrence has vanishing undivided power at this order by
`member_above`.

Assume the cuspidal commutation and lifting properties, divisibility by
$k!$ for the order-$k$ powers of the source packet labels, and
multiplicity one in the source packet. `stable_integral` proves the
stable identity, effectiveness of the individual divided derivatives and
multiplicity at most one in their sum on the target labels. In fact a
nonzero contribution at a target forces the entire undivided power to
be $k!$ copies of that label by `CuspidalDerivative.highest`. Two source
occurrences contributing there must agree by `CuspidalDerivative.unique`
and source multiplicity one. This argument needs no divisibility at the
next order and no separate rank support hypothesis on the powers.
