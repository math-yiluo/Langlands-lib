# Bounding a compactly averaged trace on the full slice

This module derives the trace estimate needed for the passage from a
bounded character numerator to matrix coefficient bounds. The motivation
is Knapp, *Representation Theory of Semisimple Groups* (1986), Theorems
12.23 and 12.26(a), printed pp. 456 and 460–462. The proof uses a compact
average estimate as a hypothesis.

## Estimate

Suppose $R$ has $⁰G=G$ and trivial split Lie component. Take Haar measure
$\mu$ on $⁰G$ and normalized Haar measure $\nu$ on the maximal compact
subgroup $K$. Write $D(g)=\sqrt{|D_\ell(g)|}$, with $D_\ell$ the Weyl
discriminant. Assume that the Hilbert representation $\pi$ has a regular
character function $\Theta$ for trivial split character, that
$D(x)|\Theta(x)|\le B$ at regular $x$ for some $B>0$, and that a continuous
nonnegative $W$ on $G$ satisfies

$$
\int_K D(xk)^{-1}\,d\nu(k)\le W(x)
$$

for $\mu$-almost every $x$, using extended nonnegative reciprocals. Given
$a\in C(K,\mathbb C)$ such that $P=\int_K a(k)\pi(k)\,d\nu(k)$ has
finite rank, `traceFunction_bound` proves

$$
 |\operatorname{tr}(P\pi(g))|\le \|a\|_\infty B W(g)\qquad(g\in G).
$$

## Proof

The function `traceFunction` is $T(g)=\operatorname{tr}(P\pi(g))$.
Expanding the trace on the range of $P$ expresses it as a finite sum of
continuous coefficients. Integrating a test $f$ against this expansion
moves the continuous linear functionals through the Bochner integral and
gives $\operatorname{tr}(P\pi(f))$ (`integral_traceFunction`). By
`integratedOperator_fullSliceLeftAverage`, $P\pi(f)$ integrates the test
$y\mapsto\int_K a(k) f(k^{-1}y)\,d\nu(k)$. The character identity therefore
expresses its trace as the pairing of this averaged test with $\Theta$.

The polynomial numerator formula for the discriminant has nonvanishing
denominator, giving continuity. Conjugacy of the adjoint actions of $xy$
and $yx$ gives equality of their characteristic polynomials, hence equality
of the discriminants. Thus the average hypothesis also holds with $D(kx)$.
Apply `CompactCompression.test_average_le` to the pairing to get
$|\int fT|\le\|a\|_\infty B\int |f| W$.

`fullSlice_pointwise` transports Haar measure to $G$ by the full slice
equivalence. In every open neighborhood of a point choose a compact
neighborhood inside it, then a smooth nonnegative function supported in
the latter and equal to one at the point. Its complexification is a slice
test by `mem_testFunction_of_fullSlice`. The localization lemma
`CompactCompression.pointwise_of_test` gives the asserted pointwise bound.
