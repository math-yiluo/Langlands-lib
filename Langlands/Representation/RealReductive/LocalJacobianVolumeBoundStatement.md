# Weighted volume from local Jacobians

Let $X$ be second countable with measurable open sets and a measure
$\mu$. Let $E$ be a finite-dimensional real normed space with a Borel
additive Haar measure $\nu$. Consider a weight $w:X\to[0,\infty]$
continuous at the points of $S\subseteq X$. Fix a measurable set
$B\subseteq E$, a relation $r$ assigning at most $N$ points of $X$ to
each $y\in B$, and constants $K,C>0$.

For every $x\in S$ suppose there are maps $\varphi:E\to X$ and
$\psi:E\to E$ with the following properties.

* $\varphi$ is continuous, sends zero to $x$ and maps neighborhoods of
  zero to neighborhoods of $x$. For every measurable $T$ in a sufficiently
  small neighborhood of zero, $\mu(\varphi(T))\le K\nu(T)$.
* Near zero, $\psi(t)\in B$ and $\varphi(t)\in r(\psi(t))$.
* $\psi$ is $C^1$ at zero and $w(x)<C|\det D\psi(0)|$.

`LocalJacobianVolumeBoundStatement` bounds the measure of $S$ under
`μ.withDensity w` by $CKN\nu(B)$. The estimate is a local form of the
change of variables formula with bounded multiplicity. It is designed
for applications in which different branches of a system of equations
supply the coordinates near different points. A bound on the number of
solutions at a given coordinate value controls the overlap of the
images after partitioning the source.
