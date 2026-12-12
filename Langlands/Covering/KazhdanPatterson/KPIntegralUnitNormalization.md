# Integral test functions for the unit orbital identity

The base test function `kpIntegralUnitFunction` is the characteristic
function of the integral subgroup. The function `kpCoveredIntegralUnitFunction`
is supported on the preimage of the base subgroup of the local splitting.
It evaluates a lift by multiplying it by the inverse of the split lift at
its projection and applying the inverse coefficient character to the resulting
kernel element. For an integral splitting these are the functions used in the proof
of Kazhdan–Patterson, *Towards a generalized Shimura correspondence* (1986),
Theorem 5.2, p. 212.

On the unit-determinant locus the spherical unit functions agree with
these test functions. In positive rank, if an element of the form \(k a I\)
has unit determinant with \(k\) integral, then \(a^r\) is a unit. Thus
\(a\) is a unit and the element itself is integral. This also applies
to the projection of a covered compact coset modulo the center, because
a covered central element projects to a scalar. On the full preimage
of the integral subgroup every lift factors uniquely as a split lift
times a kernel element. The spherical coset formula evaluated at that
factorization gives the covered test function. If the base point is
integral, the determinant of every conjugate and of every conjugate
of its power remains a unit. The orbital identities for the two pairs
of test functions then agree for the same quotient measure.

In odd degree the scalar covariance of the star lift transports the identity
from an integral representative up to scalar and conjugacy. The support
criterion gives zero on both sides when no such representative exists.
Regular semisimplicity of the power is preserved by these changes of
representative, so the normalized identity on the integral subgroup implies
the unit identity in odd degree.
