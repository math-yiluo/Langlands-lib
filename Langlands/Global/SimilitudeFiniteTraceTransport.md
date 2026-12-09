# Finite trace compatibility and Haar transport

`AreFiniteCongruenceTraceCompatible` expresses the finite condition of
`AreTraceCompatible` for a fixed pair of Haar factors and a fixed order.

An algebra equivalence over the finite adeles intertwining the two involutions
also identifies their finite adelic similitude groups. The image of the
congruence subgroup for an order is the congruence subgroup for the transported
order. The corresponding Lie lattices have equal absolute trace Gram
determinants, by `abs_traceGramDet_eq_transportedOrder`. Order independence
allows the original order to be used on both groups.

Conversely, for a simple rational algebra, suppose two Haar measures satisfy
the finite compatibility condition for a full order. Compare them with the
transported measure at the product of the two divisibility thresholds. At that
level the measures on the target group have the same normalized volume for
the same order and Lie lattice basis. The Haar uniqueness lemma
`haar_eq_of_finiteCongruenceTraceVolume_eq` then identifies them.
