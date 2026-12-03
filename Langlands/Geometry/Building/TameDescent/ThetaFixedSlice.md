# The affine slice through a fixed point in an apartment carrying a fixed torus

Let \(K=F^{\mathrm{ur}}\). Suppose a group acts on a connected reductive
\(K\)-group \(H\) and on its reduced building by compatible chart
isomorphisms. Let \(i:S\to H\) be a torus map fixed by all the
automorphisms of \(H\). Given a translated chart carrying \(i\) through
a torus factor \(f\), and a fixed point in this chart, the affine slice
through that point in the reduced real cocharacter directions of \(f\)
is pointwise fixed. This is `ThetaFixedSliceStatement`.

The chart formula gives commutation with fixed rational points.
It also carries an affine interpolation to the interpolation in the
image chart. If the two endpoints are fixed,
`IsThetaBuildingAction.fixes_lineMap` uses the agreement of segment
coordinates on overlaps to identify the two interpolations in the
building. This supplies segment closure of the fixed locus in the
given chart.

The evaluation of a cocharacter at a unit of order one acts as
translation by the class of its negative in the real cocharacter
quotient. `thetaFixedSlice` uses this formula after the torus
factorization. The fixed locus in the source real cocharacter space
contains the origin, is stable under translations by the integral
cocharacters, and contains segments between its points. The existing
lattice-translation lemma then gives every real cocharacter direction.

The argument formalizes the fixed-slice inclusion used in
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Proposition 12.4.1 as replaced in the corrections of 1 November 2024
(p. 47). The passage from the rational-point orbit to the real affine
slice is the convex-hull argument of Prasad–Yu, *On finite group actions
on reductive groups and buildings* (2002), §1.5.1(ii) (p. 551).
