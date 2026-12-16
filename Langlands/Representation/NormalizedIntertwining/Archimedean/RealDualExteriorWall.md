# A length-two exterior bound from a triangular functional

`RealDualExteriorWall` gives a sufficient condition for the length-two
hypothesis of `realDualExteriorUpper`. Let $\delta$ be an irreducible admissible
real discrete series of rank two and let $\Re v\leq \Re u-2$. Suppose the
centered descending induction of two copies of $\delta$ has a nonzero
functional with normalized exponents
$$
(u-1/2, u+1/2, v+1/2, v-1/2)
$$
which annihilates all strictly upper matrix units and also $E_{10}$, using
zero-based indices. The diagonal eigenvalues include the usual $\rho$ shift.
This existence hypothesis is `DoubleWallFunctional` and is assumed here.
Then for every complex trace shift $c$, every exterior degree, and every
centered segment quotient of length two, the parameter multiset of each
supported character on the dual exterior tensor contains at most one copy of
$z=u+c+1/2-1$.

The proof of `centeredSegmentHeadMap` works for every positive length. The
normalized reversal of a decreasing discrete induction has maximal proper
kernel by `realReversalImage_head`. By `realDecreasingQuotientHead` the
surjection onto its image factors through the given segment quotient. The
resulting map out of this irreducible quotient is surjective onto a nonzero
module and hence injective. Thus the quotient presentation has the same kernel
as the reversal.

The proof of `realDualExteriorWall` now applies `realDualExteriorHead` to this
presentation. After adding $c$ to each entry, the exterior selection subtracts
one on a subset of coordinates. The last two coordinates have real part below
$\Re z$ even before selection. Coordinate one can attain $z$ only when
selected. In that case the equation for $E_{10}$ forces selection of coordinate
zero, which lowers that entry below $z$. The multiplicity bound follows by
counting $z$ in the sum of four singleton multisets. This argument uses the
functional on the induction itself and requires no descent of the functional
to its simple quotient.
