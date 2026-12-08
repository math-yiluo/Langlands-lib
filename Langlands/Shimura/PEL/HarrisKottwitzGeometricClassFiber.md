# The rational conjugacy fiber over a real and a finite adelic class

`GeometricSide.realFiniteFiber` selects the indices of a Harris trace expansion whose rational
representatives have prescribed ordinary real and finite adelic conjugacy classes.
`GeometricSide.card_realFiniteFiber` identifies its cardinality with the number of rational
conjugacy classes lying over those two classes when both local orbital integrals are nonzero.

Each nonzero orbital integral gives a conjugate where its test function has nonzero value.
Real conjugation can be carried out in the norm-one group, where the conjugation formula for
normalization recovers the original real orbit after multiplying by the positive scalar of the
rational point. The real and finite conjugators form a point of the adelic quotient group.
Their product test value is nonzero, so the geometric expansion contains that rational
conjugacy class. The distinctness of the expansion's rational classes then identifies the
finite fiber with the quotient `RationalClassesAtRealAndFinite`.
