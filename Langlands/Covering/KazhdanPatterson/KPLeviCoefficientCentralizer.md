# Centralizers in semisimple descent on the norm-one Levi

For a block shape $B$, `kpLeviNormOne` is the image in the ambient adelic
group of the common kernel of the block determinant norms. It is closed by
the closed embedding of the block product, and contains the rational Levi
by the product formula. `kpLeviCoefficientCentralizer B x` intersects it with
the centralizer of the rational semisimple part of $x$. On the covering side
`KPTraceCoverData.coefficientCentralizer` intersects its inverse image of the
norm-one group with the centralizer of the rational lift of that part.

These groups implement the centralizers needed for the support and descent
of Levi coefficients. Suppose the ground field contains a primitive $n$th
root of unity, $n>0$, and `KPMezoAssumptionOne` holds. For primary blocks,
`KPPrimary.mem_power_adjoin` recovers each block from its power by a
polynomial. The polynomials may depend on the block. After scalar extension
to any commutative algebra, an element of the Levi commuting with the power
therefore commutes with the original element. In particular this holds over
the adeles, and applies to the semisimple parts by `KPPrimary.semisimple`.
This proves `kpLeviCoefficientCentralizer_pow`.

In ambient rank greater than one, `KPTraceCoverData.goodLevi_iff_pow` gives
goodness of the lift of the semisimple power. Hence
`coefficientCentralizer_pow` identifies its covering centralizer in the
norm-one Levi with the full preimage of the ordinary group for $x$.
`coefficientCentralizer_rational_map` gives equality of the images after
intersection with the respective rational subgroups, using the splitting
on rational points.
