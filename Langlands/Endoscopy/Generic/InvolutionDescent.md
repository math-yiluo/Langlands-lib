# Twisted descent in a finite-dimensional algebra with involution

`InvolutionDescentStatement` gives the pushforward and fiber formula of
Varma, *On descent and the generic packet conjecture*, Theorem 4.5 and
Proposition 4.8(a), pp. 127–128 and §4.3, pp. 130–131, in the setting of an
algebra anti-involution. The first group variable is inverted relative to
Varma.

Let $F$ be a nonarchimedean local field of characteristic zero with a
nontrivial ultrametric norm and proper metric. Let $A$ be a finite-dimensional
normed $F$-algebra with a unital $F$-linear anti-involution $\sigma$. Take
second countable locally compact totally disconnected Hausdorff groups
$G,H$ with two-sided Borel Haar measures $\mu,\nu$. Suppose a monoid map
$\rho:G\to A$ is an open embedding and $\theta$ is a group automorphism
such that $\sigma(\rho(g))=\rho(\theta(g)^{-1})$. A group embedding
$\iota:H\to G$ identifies $H$ topologically with the fixed subgroup.

Suppose $V\subset H$ is clopen and conjugation invariant. For each $m\in V$,
assume all characteristic roots $z$ of left multiplication by $\rho(\iota(m))$
on $A$ satisfy $\|z-1\|<\|2\|$ in the given algebraically closed ultrametric
normed extension of $F$. Set

$$d=\dim_F\ker(\sigma-1),\qquad \delta=|2|_F^d,$$

where $|\cdot|_F$ denotes the modulus for additive Haar measure. The
self-adjoint subspace is the moving space because the differential of
$\theta$ is $-\sigma$.

There exists a bilinear pushforward $P$ of Schwartz–Bruhat tests. Its pairing
with a test on $G$ integrates the tensor on $G\times V$ against the test
pulled back by $q(g,m)=g\iota(m)\theta(g)^{-1}$. Its support lies in the
image under $q$ of the tensor support in $G\times V$, and for $m\in V$

$$P(u,b)(q(g,m))=\delta^{-1}\int_H u(g\iota(j))b(j^{-1}mj)\,d\nu(j).$$

This form of descent leaves the set $V$ and its spectral bound explicit.
It requires no choice of coordinates on either group.
