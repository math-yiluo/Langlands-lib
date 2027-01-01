# Unfolding a compact test in two subgroup directions

`Langlands.Global.OpenCell.UnfoldingStatement` states a double unfolding
identity for a compact test $K$ on a Hausdorff group $G$. All three groups
$G,U,V$ are second countable topological groups with their Borel structures.
Let $i:U\to G$ and $j:V\to G$ be continuous homomorphisms. Let $S,T$ be
fundamental domains for left translation by countable subgroups
$\Delta\subset U$ and $\Lambda\subset V$, respectively. They have compact
closures and finite measure for the given s-finite left invariant measures
$du,dv$. Put $\nu=j_*(dv|_T)$.

Fix $a\in G$ and a countable discrete subgroup $\Gamma$ of $G$. Suppose
that the products $j(l)^{-1}b(t)i(d)$ for $(t,l,d)\in\tau\times\Lambda\times\Delta$
are distinct elements of $\Gamma$, where $\tau$ is countable. Assume they
include every $g\in\Gamma$ for which $j(y)^{-1}g i(x)a\in K$ for some
$y\in V,x\in U$. Then

$$
\int_G\int_S\sum_{g\in\Gamma}1_K(h^{-1}g i(x)a)\,du(x)\,d\nu(h)
=\sum_{t\in\tau}\int_V\int_U 1_K(j(y)^{-1}b(t)i(x)a)\,du(x)\,dv(y).
$$

The left side uses real integrals. On the right each iterated integral is
nonnegative and converted to a real number before summation. The measures
retain their original scales on both sides.

This is the fundamental domain integration formula applied twice. The
factorization turns the subgroup indices into left translations of $y$ and
$x$. In applications to an open cell, $b(t)$ can index torus points and
the two homomorphisms can come from opposite unipotent subgroups. The
hypotheses isolate the required factorization on the support of the test.
