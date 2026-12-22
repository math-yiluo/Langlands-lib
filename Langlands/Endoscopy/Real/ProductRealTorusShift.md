# Elliptic sections of compact torus cocycles

`TorusCocycle.elliptic` realizes a tuple of circle cocycles as a section of
the elliptic torus L-group from `RealTorusLiftStatement`. An enumeration $E$
identifies the plane indices. The multiplication law follows coordinatewise
from the inversion action of the nonidentity Galois element. Continuity of
the dual component follows from continuity of the coordinates.

`cohomologous_iff_elliptic` compares two sections. Conjugation by the dual
torus element $t$ contributes the factor $t_i/w(t_i)$, which is one on the
complex subgroup and $t_i^2$ on its other coset. Transporting the coordinates
by $E$ and its inverse yields the two directions of the equivalence with
`Cohomologous` from `ProductRealTorusClasses`.

If the standard degree is $2(m+1)$, the frame uses half-sum entries
$0,1,\ldots,m$. The elliptic convention lists $m,m-1,\ldots,1$ and appends
a zero. `chamberOrder` maps each elliptic index to its half-sum entry.
These entries are distinct and the two index sets have equal cardinality.
`chamberOrder_rho` proves compatibility of the two half sums.

For strictly decreasing positive weights with an appended zero, the normalized
cocycle `ofWeights` of the transported list gives exactly `shiftedSection` by
`elliptic_shifted`. Indeed, its value on each axis is the ratio character
raised to the weight minus the half-sum entry. `torusRho_le` ensures that this
difference agrees with subtraction in the natural numbers used in the elliptic
section. The identity holds on both components of the Weil group.
