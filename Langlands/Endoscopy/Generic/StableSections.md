# An open section for regular stable Lie classes

Let $G$ have a kernel $P$ satisfying `P.IsKernel` over a nonarchimedean
local field $F$ of characteristic zero. Fix an algebraic closure $K$
and a system $E$ of representatives of the rational Cartans. Give
$$
 Z=\coprod_i\mathfrak g_{E_i}
$$
the disjoint union topology, and write $p$ for the map forgetting the
Cartan index.

`StableSectionsStatement` gives an open $U\subset Z$ consisting of
ambient regular points such that for each regular rational Lie algebra
point $x$ there is exactly one $u\in U$ with $p(u)$ stably conjugate
to $x$ over $K$. Furthermore $u\mapsto[p(u)]$ is an open embedding into
the quotient of the full Lie algebra by stable conjugacy.

This derives the representative space from the finite stable graphs and
the local Cartan slice criterion. It provides stable coordinates for the
target integral in the ordinary Lie algebra comparison for AGIKMS,
Appendix D.3, pp. 183–185.
