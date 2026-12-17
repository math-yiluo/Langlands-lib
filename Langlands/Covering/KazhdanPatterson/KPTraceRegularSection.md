# Centrally matched regular cells in tame degree

`KPTracePlace.regularSection` proves `RegularSectionStatement` for a tame
trace place with normalized integral splitting. For any diagonal tuple $a$
with strictly increasing multiplicative valuations, `sectionPair` consists
of `kpRegularCellTest a` and a modification of `kpSectionCellTest` for the
same tuple. On the cover, `powerCut` restricts the section test to elements
whose projected determinant is an $n$th power and divides by $|\mu_n(F)|$.

This pair satisfies `Matches` with the central measures of the trace place.
The $n$th power of every point where the linear test is nonzero is regular
semisimple. On the covering side the projection of every point with nonzero
test value is regular semisimple and has determinant an $n$th power.

The argument combines the diagonal section formula of `KPSectionCellMatch`
with the central averaging theorem for the star pullback. A translate of a
star image by a coefficient still projects to an $n$th power. Thus the cut
does not change those values except for its constant divisor. Anti-genuineness
makes every term in the coefficient sum equal, cancelling the divisor.
`kpSectionCellTest_star` now gives the cell indicator divided by the Weyl
factor at the powered diagonal. On the cell, the two Weyl factors are
constant and nonzero, so the pullback is precisely the linear test. Off the
cell both sides vanish. For regularity, powers take the linear cell into the
cell for $a^n$. A nonzero value of the projected covering test comes from a
coefficient translate in the covering cell and hence also projects into the
cell for $a^n$. This tuple still has strictly ordered valuations. The support
and pullback identities allow `matches_star` to give central matching.
