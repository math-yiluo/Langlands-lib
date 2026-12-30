# Identity diagrams on regular stable classes

`IdentityDiagramsStatement` supplies the geometric incidence hypothesis of
[`IdentityComparisonStatement`](IdentityComparison.md). It is a geometric
step in the reduction of the stable kernel calculation for AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical
groups*, Appendix D.3, pp. 184–185.

Let $F$ have characteristic zero and let $K$ be an algebraic closure.
Consider an ordinary context on three copies of $H$. Suppose the two
pinnings agree, the map between their cocharacter lattices is the
identity under this identification and the twist on $K$-points is the
identity. Then the cocharacter map carries roots in the sense of
`OrdinaryContext.CarriesRoots`, and every regular $x$ has an admissible
image at $x$ itself. Moreover every regular point is a row. For $y,x$
with at least one regular, a diagram from $y$ to $x$ exists if and only
if $y$ and $x$ are conjugate over $K$.

The equality of the lattice maps is heterogeneous because their types
depend on the pinnings. The conclusion concerns the existence of diagrams.
It does not require a choice of transfer factor or additive character.
