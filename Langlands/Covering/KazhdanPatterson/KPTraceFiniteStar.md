# Finite coordinates of the corrected adelic power

`kpTraceFiniteSign` is the extra sign in the local star map, viewed in the roots of unity of the number field. It is one in odd degree. In even degree the sign is an integer unit, so its image in the completion agrees with the sign used in the local formula.

`kpTraceFiniteStar` transports the corrected power coordinate from the adelic local cocycle to the determinant-twisted local cocycle used for trace matching. The equivalence preserves projection and transports coefficients by the embedding of roots of unity. Powers of lifts are independent of the lift, and `WeilHilbertSymbol.kpNumberFieldPlacePairing_finite` identifies the determinant correction after transport.

`kpTraceStarFamily` specifies a restricted representative for the rational lift of $x^n$ with the given sign corrections at every place and the prescribed twisted star images at finite places. `kpTrace_exists_star_family` obtains it from `kpTraceLocalPower_product` when the signs extend the finite signs, have finite multiplicative support and have product one. `kpTraceStarFamily_of_odd` supplies the constant family in odd degree. The general construction retains the reciprocity hypothesis in even degree.
