# Unitarity of the quotients in the general linear Levi

This is the representation-theoretic input to the quotient in §3.3,
pp. 66–69 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3. It concerns the general linear groups over a finite
extension of \(\mathbb Q_p\). The character and self-dual Haar measure
are supplied for the normalized operators used in the quotient construction.
Neither enters the resulting properties of the representations.

Let \(A\) be a system of strings on a block shape \(B\). For every
summand \(j\) of row \(i\), `DiscreteSeries` requires the smooth
representation \(\tau_{ij}\) to be irreducible, unitarizable and
square-integrable modulo the center. If the degree of the string is
\(d\), the associated Speh representation is the unique irreducible
quotient up to isomorphism of the normalized product
\[
  \tau_{ij}|\det|^{(d-1)/2}\ \times\ \cdots\ \times\
  \tau_{ij}|\det|^{-(d-1)/2}.
\]
`Factors` specifies the ranks for a family \(J\) of such representations.
`IsSpehFamily` imposes the Speh condition of `Classification.SpehDatum`
on every \(J_{ij}\). `rowProducts` gives \(\pi_i=\mathop{\times}_j J_{ij}\)
in the original summand order.

`UnitaryStringRowsStatement` asserts that every untwisted product at a
single weight is irreducible, admissible and tempered, that a Speh family
exists, and that **every** such family yields unitarizable irreducible
quotients \(\pi_i\) of the products ordered by distinct decreasing
weights in row \(i\). In these last products each weight block carries
its common real twist as specified in `WeightGrouping`.

This formulation separates the discrete-series input from the conclusion
on the Levi. It combines the GL Speh construction, irreducibility of
unitary products and the quotient comparison applied within each row.
It makes no assumption on the unitarity of a classical-group packet.
