# Detecting point masses in finite norm-one coordinates

Fix a number field \(K\), a radicand \(d\in K\), a finite set \(S\) of
finite places and a region \(W\) in the product of the pairs of completion
coordinates. A `LocalRow d W` consists of norm-one points at these places
with coordinates in \(W\). There is no regularity restriction on this tuple.
The tests in `finiteTest` are restrictions of Schwartz–Bruhat functions on
the ambient coordinate space. The associated `finiteDistribution` evaluates
a finitely supported complex sum of point masses on these tests.

For open \(W\), `finiteTest_separates` constructs a test supported in \(W\)
which is one at a specified tuple and zero at the other members of any
prescribed finite set. Indeed, the coordinate map is injective by
`Cayley.coords_injective`. The finite product is locally compact because
each completion has a compact open valuation ring, and totally disconnected
by ultrametricity. Remove the other finitely many images from \(W\) and
use `exists_compact_clopen` to find a compact open neighbourhood of the
chosen image inside the remainder. Its characteristic function works.

Applying this test to the union of two supports gives
`finiteDistribution_injective`. In particular, cancellation is detected
at each tuple after collecting any repeated masses. If \(d\) is nonsquare
in \(K\) and \(W\) is open, `interpolate_finiteDistribution` shows that on
each finite list of tests the distribution is a finite linear combination
of evaluations at regular global rows. This follows from `sample_iff` in
`RealProductFiniteRows` applied to the continuous restrictions, since the
local masses themselves already give a common linear combination.
