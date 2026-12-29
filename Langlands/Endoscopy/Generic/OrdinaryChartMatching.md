# Matching in ordinary group charts

`OrdinaryChartMatchingStatement` gives a sufficient condition for the
local group matching used in the reduction of AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, Appendix D.3,
pp. 182–187. This is a derived criterion for a pair of ordinary groups.

Take two affine group schemes locally of finite type over a nonarchimedean
local field, a field extension, an ordinary Lie datum and two kernels
for the same additive character. Assume convergence, regularity of all
row points, coherent centralizer measures and constant regular orbit
dimensions $d,d'$ on the respective sides. The Lie datum must satisfy
`KernelRows.Homogeneous` under square scaling. Use the measured rows of
`ordinarySource` and `ordinaryTarget`.

On the rational points take two identity-twist transfer data indexed by
the same set, normalized for the respective ambient Haar measures.
Assume both charts identify conjugacy with the Lie action on their
domains. Let $v,w$ be functions to a common topological space, continuous
at the identities and with $v(1)=w(1)$. On every conjugate of every
representative at index $\gamma$, the respective functions must take the
same prescribed value $c(\gamma)$.

Fix a neighborhood $U$ of $v(1)$. For each $\gamma$ with $c(\gamma)\in U$
require a common ordinary row giving `ChartRows.Fiber` on both sides.
This condition compares the orbit representatives, the chart domains,
the centralizer normalizations and the weights at the original scale.

Then `OrbitalNeighborhoods` holds for equality of the two weighted
ordinary orbital sums at every index. Thus one can fix neighborhoods
of the identities independently of the nonzero scale. For group tests
supported there, equality on every corresponding pair of row classes
in the scaled charts implies all the group matching equations. The
criterion leaves the construction of the charts and their fibers open.
