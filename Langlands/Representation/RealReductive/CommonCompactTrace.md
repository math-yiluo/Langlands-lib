# A common finite-dimensional space for traces

This module gives an internal version of the finite compression used for compact
components in Harish-Chandra, *Discrete series for semisimple Lie groups II*
(1966), Theorem 10, pp. 52–53. The source of all the tests is fixed, even when
the test functions themselves vary.

For a finite-dimensional complex representation $E$ of $K$ with continuous
coefficients and an admissible representation $V$, `OrderZero.common_space`
uses finite dimensionality of $\operatorname{Hom}_K(E,V)$. Take the sum $W$ of
the ranges of a basis of this space. Each range is stable, the sum is finite
dimensional, and expansion in the basis shows that every intertwiner has range
in $W$.

In `OrderZero.common_trace`, $K\le H\le G$, the target is the restriction to
$K$ of a Hilbert representation $\pi$ of $G$, and $F$ maps $E$ linearly and
equivariantly into continuous compactly supported functions on $H$ with left
translation. For every vector $y$, left invariance of Haar measure makes
$$
x\longmapsto \int_H F(x)(g)\,\pi(g)y\,dg
$$
an intertwiner. Thus the integrated operator for $F(x)$ factors through the
same $W$ for every $F,x$. Its trace equals the trace of the compression to $W$
by `operatorTrace_finite_compression`. Taking an orthonormal basis of $W$ and
moving each inner product inside the integral gives the asserted sum of
integrals. The basis vectors are $K$-finite since their orbits lie in $W$.
