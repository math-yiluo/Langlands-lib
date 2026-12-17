# Compact matching pairs at tame finite places

`KPSectionFinitePair` packages continuous compactly supported test functions
at one finite place with the inverse kernel character on the covering
side. Both functions must be locally constant. The linear factor must be
invariant under multiplication by scalar $n$th roots of unity. The last
condition is `kpTraceFiniteMatch`, the normalized orbital identity at
matrices with regular semisimple $n$th power, expressed using the twisted
coordinates of the covering group.

`KPSectionFinitePair.unit` gives such a pair at any tame finite place
in rank $r+1$. As in the rank-two calculation of `KPJointFiniteTest`,
`covered_unit_eq` identifies the adelic local unit with the compact
covered integral unit. On the integral subgroup the twisted equivalence
sends the section with trivial coefficient to the normalized lift.
It carries the coefficient into the local roots of unity compatibly with
the fixed character. Outside the subgroup both functions vanish.
This permits application of `kpCompactUnitTransfer` and the unrestricted
unit theorem. A scalar whose $n$th power is one is an integral unit, which
gives scalar invariance. The linear indicator is one at any integral
matrix, and all its nonzero values are equal. This proves `unit_detects`
for the calibration criterion.
