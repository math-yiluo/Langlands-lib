# Central averaging on geometric distributions

`twistedCentralGeom` proves `TwistedCentralGeomStatement`. The argument extends
the point calculation in `TwistedCentralSlice` to the finite presentations in
`TwistedGeometric`. It implements the passage to auxiliary tests in
Mœglin–Waldspurger II §1.10 for the compact recursion of VIII §2.2, under the
laws and presentation hypotheses of the statement.

Choose a compact lift of each auxiliary test. `TwistedCentral` gives a linear
map on the tests whose value at a point is the central average, independent
of the lift. Linearly combine these evaluations with a finitely supported
coefficient family \(c\), obtaining a map \(R\) into the dual of the auxiliary
test space.

The essential step is to use a **single** cutoff for a whole relation. Take
the indicator of the finite set of image heights of the points in the support
of \(c\). The slice identity evaluates every summand on the same compact
upper test. The sum is therefore the compact integral of `P.combine c` on
that test. In particular \(\ker(P.\mathrm{combine})\subseteq\ker R\).
A linear right inverse of `P.combine` now gives the desired factorization.
The same identity holds for any finite cutoff equal to one at those heights.

Spanning by measured generators gives uniqueness. The inverse character
law on each generator kills the span of the central relations. For support,
enlarge the compact bound for the points to a compact neighborhood. The
continuous projection sends the closure of a carrying set into the closure
of its image. Avoidance of the enlarged conjugacy saturation then implies
vanishing on each generator in the presentation, hence on the distribution.
