# Comparing a relative cutoff with a lattice weight

`CutoffComparisonStatement` gives a Lie algebra version of the passage
from the exact cutoff calculation in Arthur, *A local trace formula*
(1991), pp. 38–39, to the exponential integral estimate (4.11) on p. 33.
It isolates an estimate used in the geometric expansion of Waldspurger
(1995), V.3, pp. 63–64. The geometric hypotheses below specify what
must be verified for a choice of truncation.

Assume the normalized orbital bound `OrbitalBoundStatement`. Let $G$ be
connected reductive over a nonarchimedean local field $F$ of characteristic
zero. Fix a regular semisimple Lie algebra element $x$, its rational
centralizer $T$, and Cartan $\mathfrak t$. There is a rate $\varepsilon>0$
depending only on these data.

Use a kernel $P$ with coherent measures. Take a closed central subgroup
$A\le T$, compatible orbit measures and height coordinates as in
[CutoffLattice](CutoffLattice.md). Thus $A$ carries the same measure in
$G(F)$ and in $T$, the torus measure comes from $P$ at $x$, and
$H:A\backslash T\to\mathbb Z^d$ is surjective, additive on products of
representatives, with compact zero fiber of volume $c$. Let
$L:G(F)\to\mathbb N$ be subadditive and dominate every $|H_i(At)|$ at $t$.
Write $\pi(p)=Tp$.

Fix Schwartz–Bruhat functions $f,g$ and additive Haar measure $dZ$ on
$\mathfrak t$. Assume that for each regular $z\in\mathfrak t$ and $p$
such that either test is nonzero at $\operatorname{Ad}(p^{-1})z$, the
coset $Tp$ has a representative of length at most
$a\max(1,-\log |D^G(z)|_F)$, for a fixed $a>0$.

For $D\ge0$ and $e\in\mathbb N$ there is a constant $B\ge0$ uniform in
the following choices.

* Take $R\ge1$, $N\in\mathbb N$ with $N\le DR$, and $U\subset A\backslash
  G(F)$ with a real continuous compactly supported cutoff lift $b$. For
  $Ap\in U$ require $L(p),L(p^{-1})\le N$.
* Let $V$ be a measurable complex weight on $(T\backslash G(F))^2$
  satisfying $|V(\pi(p),\pi(q))|\le D(R+L(p)+L(q))^e$ for all $p,q$.
* Whenever $L(p),L(q)\le aR$, require a finite $S\subset\mathbb Z^d$
  with $V(\pi(p),\pi(q))=c\,\#S$ and, for every $t\in T$,
  $A p^{-1}tq\in U$ exactly when $H(At)\in S$.

Let $J$ be the [fixed cutoff density](FixedCartanTrace.md) of $b$, and
let $J'$ use the same double orbital integral, discriminant and extension
by zero with weight $V$. Both double integrals converge absolutely at every
regular point. Both densities are integrable and satisfy
$$
\int_{\mathfrak t}|J(z)-J'(z)|\,dZ \le B e^{-\varepsilon R}.
$$
