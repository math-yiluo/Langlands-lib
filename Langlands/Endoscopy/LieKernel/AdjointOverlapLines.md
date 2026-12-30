# Geometric decay along line segments

The estimate `AdjointOverlap.fraction` combines a univariate polynomial
sublevel bound with averaging along an additive direction. It gives constants
independent of the measurable domain and the choice of direction, provided
the domain is stable under the segment and the top coefficient has a fixed
positive lower bound.

Let $F$ be a proper nontrivially normed ultrametric field, $I$ its closed
unit ball, $\mu$ an additive Haar measure on $F$, and $b=\lVert a\rVert$
with $0<b<1$. Fix a degree $d$ and constants $c,C>0$.

## The scalar estimate

`line_decay` gives $A>0$ and $0<\rho<1$ such that every degree $d$
polynomial $q$ with $\lVert\operatorname{lc}(q)\rVert\ge c$ satisfies
$$
 \mu\{t\in I:\lVert q(t)\rVert\le Cb^n\}\le A\rho^n\mu(I).
$$
Choose $N$ with $Cb^N<c$, set $k=d+1$ and take $\rho=2^{-1/k}$.
For $n\ge N$, put $m=\lfloor(n-N)/k\rfloor$. Then $N+md\le n$ and
$$Cb^n<\lVert\operatorname{lc}(q)\rVert(b^m)^d.$$
The theorem `Langlands.Analysis.polynomialSublevelMeasure` bounds even the
full sublevel set by $d\,2^{-m}\mu(I)$. Since $n\le N+k+km$, the choice
$A=(d+1)/\rho^{N+k}$ suffices. For $n<N$ the same constant works by the
trivial bound $\mu(I)$. This also treats degree zero.

## Averaging

Let $dx$ be additive Haar measure on a second countable topological vector
space $V$ as in `average`, and let $S,T$ be measurable with $dx(S)<\infty$.
Assume $x+tv\in S$ implies $x\in S$ for $t\in I$. For each such $t$,
translation gives
$$
 dx(T\cap S)\le\int_S 1_T(x+tv)\,dx.
$$
Integrate over $I$, interchange the two integrals by Tonelli's theorem and
use the bound $r\mu(I)$ on the measure of $\{t\in I:x+tv\in T\}$ for each
$x$. Cancelling the finite nonzero $\mu(I)$ gives $dx(T\cap S)\le r\,dx(S)$.

For a homogeneous polynomial $P$ of degree $d$ and coordinates $e$, the
lemma `line` uses the coefficient calculation in `HomogeneousPolynomialLine`
to give $q(t)=P(ex+t\,ev)$ with leading coefficient $P(ev)$ and degree $d$
whenever $P(ev)\ne0$. If $\lVert P(ev)\rVert\ge c$ and $T$ is contained in
$\{z:\lVert P(ez)\rVert\le Cb^n\}$, the scalar estimate applies for every
$x$. Taking $r=A\rho^n$ proves `fraction`.
