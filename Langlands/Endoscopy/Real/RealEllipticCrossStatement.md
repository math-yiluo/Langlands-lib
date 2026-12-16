# The trace resultant for opposite signs

This is a coordinate calculation for the passage from the sum over related
classes to the full Weyl sum in [Kaletha–Mezo, §6.10, pp. 73–80](https://arxiv.org/abs/2605.06922v1),
in the setting of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1](https://arxiv.org/abs/2410.13504v3).
The resultant expression is derived here from the chambers in
`EllipticDenominator` and `EllipticConnected`.

Let \(r_i\) be the sign on ordinary plane \(i\). Let \(p,q\) be the two block
sizes. The weight `rho r` counts indices \(j\ge i\) with \(r_i=r_j\), as for
the half sum of positive roots on each symplectic block. The weight `shift r`
counts indices \(j>i\) of the opposite sign. Both are zero on the last plane.
Partitioning the final segment of the index set proves that they add to
`torusRho m`. Thus for strictly decreasing positive \(k\), subtracting the
twisted half sum from `stableWeight k` and adding `shift r` gives the weight
obtained by subtracting `rho r` directly. Write \(M_r(a)=\prod_i a_i^{\mathrm{shift}_i}\).

For a tuple of units \(a\), put \(x_i=a_i+a_i^{-1}\). The local identity
proved in `pair_identity` is
\[
 (1-a_j/a_i)(1-(a_i a_j)^{-1})a_i=x_i-x_j.
\]
`crossProduct r a` is the product of \(x_i-x_j\) over positive \(i\) and
negative \(j\), multiplied by \(-1\) for each such pair with \(j<i\).
Equivalently it is the resultant of the two monic polynomials of traces,
with this fixed sign. The sign puts the smaller index first in each difference.
Writing \(D_G\) for `product` and \(D_H\) for `denominator (values r a)`,
`RealEllipticCrossStatement` asks for
\[
 D_G(a)M_r(a)=D_H(a)\,\mathrm{crossProduct}(r,a).
\]
The factors for equal signs and all the long roots occur on both sides.
This is an identity before division, also at singular tuples.

The module proves `cross_pull` by observing that inversion does not change
a trace and reindexing both products by the same permutation. `label_pull`
reindexes the sign character on the full set of planes. It follows that
`blockFactor` is unchanged by composing a signed order \(w\) on the right
with any signed order preserving \(r\). Explicitly, for source and target
chart signs \(s,t\) and compact tuple \(u\), it is
\[
  (-1)^{pq}\frac{L(w^*t/s,r)}{\mathrm{crossProduct}(r,w^*u)}.
\]

`factor_eq` compares this expression with the ratio of factors II and IV
multiplied by the reciprocal of the character model of III. It takes the
equal-rank epsilon and the splitting factor to be one. The theorem assumes
the three determinant statements and the cross product identity, simple
twisted spectrum, a normalized pairing and a duality isomorphism with the
restriction property. The lifted invariant must represent a Weyl lift, and
its connected character value must be \(\chi_{b+\mathrm{shift}}(w^*u)\),
with \(b\) zero on the last plane. The connected comparison gives the sign
and the ratio \(D_H/D_G\). By `cancel_lift` the reciprocal of III times the
connected character is \(L(w^*t/s,r)\chi_b(w^*u)\). Cancelling \(\chi_b\)
and using the displayed product identity gives `blockFactor`. Simple
spectrum implies that both denominators in this calculation are nonzero.
Identifying the actual endoscopic data and their normalized characters with
these inputs is a separate step.
