# Integral comparison through a closed embedding

`StableUnitIntegralStatement` expresses the measure calculation in
Waldspurger, *L’endoscopie tordue n’est pas si tordue*, §5.4, between
(4) and the passage to the simply connected group. It applies to a
closed embedding $i:D\to G$ of second countable locally compact Hausdorff
groups with two-sided Haar measures. Closed stabilizers $T\subset D$ and
$Z\subset G$ correspond under $i$ by a measure-preserving topological
group isomorphism. Use the quotient measures given by the Weil formula.
The compact open subgroup $K\subset G$ and its preimage in $D$ both
have volume one.

Suppose $f$ on $Z\backslash G$ is right $K$-invariant, supported over
$i(D)K$, and restricts along $i$ to $l$ on $T\backslash D$. The two
functions are integrable simultaneously and their integrals agree. In
particular no assumption of convergence is needed to transfer convergence
from one side to the other. As usual the Lean integral takes value zero
for a nonintegrable function.

This is the individual quotient calculation used for each contributing
class. It follows by integration in stages through $i(D)$, because the
image of $K$ in the outer quotient has measure equal to the ratio of the
two level volumes. The formulation keeps the quotient on $D$ itself to
allow application to the adjoint orbit of a logarithm.
