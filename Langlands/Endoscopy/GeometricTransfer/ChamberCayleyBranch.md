# A transformed sector and rescaling

This construction links the regular value formulas in
`ChamberCayleyNeighborhood` to `Wall.Comparison`. It is a step toward the
common Taylor expansion used in Mœglin–Waldspurger, vol. 1, I.5.2, proof
of (3), pp. 122–123, in the case of an ordinary connected real group.

Let $L$ be a Cayley wall with transformed exponential ray $y\exp(tX)$
for small $t>0$. A `Wall.Branch` specifies a finite wall arrangement on
the transformed Cartan Lie algebra with $X$ simple on wall $i$, a sector
$c$ whose closure contains $X$ with positive sign at $i$, and a defining
form there positive on the split vector. It also gives a linear coordinate
map $N$ to an outside chart. `Reads` is a regular value identity on $c$
at $y$. It expresses the invariant integral of a test function as a scalar
multiple of the chart extension evaluated after $N$.

`Branch.target` applies `SectorValue.near` to the identity coordinate map
and uses linearity of $N$. This gives the comparison at displacements on
the positive side at $y\exp(tX)$, with chart center $tNX$.

For each sufficiently small $r>0$, `Branch.small` gives $\|rNX\|\le 1$
by convergence to zero. `Wall.rescale` replaces $t$ by $tr$ on both
Cartans. This preserves eventual assertions at $0^+$ and gives chart
centers $t(rNX)$ of norm at most $t$. Positive scaling also preserves
simple directions, sectors and their closures. The scale depends only
on $N,X$.

`Branch.comparison` uses the source hypotheses of `RootRay.source`,
including surjectivity of the source coordinate map for the comparison,
a common nonzero source scalar, and the same Schwartz function in the
three identities. Combining the two moving identities at time $tr$ gives
`Wall.Comparison` on the rescaled wall, with the original functions
and source direction $rv$. The existence of the sector data and the
regular value formulas is assumed.
