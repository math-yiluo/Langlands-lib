# Stabilization of the Harris geometric trace expansion at infinity

`GeometricSide.value_eq_of_stableOrbitalIntegrals` compares two rational geometric expansions
with the same finite test and the same ambient product measure. It assumes the hermitian-twist
covolume comparison, independence of the finite congruence-volume formula from the order, and
the rational representative theorem. For division data in the Harris rank range, equality of
the real stable orbital integrals at density scale one implies equality of the two expansions.

The proof uses the finite union of the pairs of stable real classes and ordinary finite adelic
classes appearing in either expansion. Within one pair, `GeometricSide.stableFiniteFiber`
selects the rational indices and the real stable class measures partition them by ordinary
real class. Transporting finite orbital measures along the finite conjugators identifies
their orbital values. The conditional rational covolume comparison gives one covolume for
the entire pair. When both local orbital values are nonzero, the geometric indices count all
rational classes with the specified local classes. The class-change equivalence gives the
same count for each ordinary real class in the stable class. The real sign is constant on
these classes, so their sum is one coefficient times the signed real stable orbital integral.

This is the regrouping of the geometric side of Kottwitz (1992), §4, specialized to a fixed
finite test. Here each finite component is kept in an ordinary adelic conjugacy class.
Kottwitz's fully regrouped expression inserts the product of the local signs. The comparison
here uses only the sign in the real stable orbital integral.
