# Rational index for a Levi in the ambient simply connected cover

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4
(p. 144), decomposes an $R(F)$-orbit into finitely many $R_{\rm sc}(F)$-orbits.
The resulting representatives occur in §5.4 (5)–(6), p. 154.
`LeviCoverIndexStatement` gives a sufficient group index bound for this
finiteness, independently of the element of the Lie algebra.

Let $F$ be a nonarchimedean local field of characteristic zero with
algebraic closure $K$. Let $N$ be the centralizer of a split subtorus
in a connected reductive group $G$, and $P$ its inverse image in the
simply connected cover of $G_{\rm der}$. Take $P$ and $N$ with pinnings
over $K$ and let $f:P\to N$ be the restriction of the covering map as
in `IsAmbientLeviCover`. The assertion is

$$
[N(F): f(P(F)) Z_N(F)] < \infty,\qquad
\operatorname{Ad}(z)X=X\quad(z\in Z_N(F),\ X\in\mathfrak n(F)).
$$

Here `schemeCenterPoints` evaluates the scheme centre on $F$.
The map `rationalCoeffEquiv` identifies sections over the base with
affine points over the base field for the adjoint action. These are the
two properties of the subgroup required by `SimplyConnectedOrbitsStatement`.

The index bound comes from the ambient central isogeny
$Z_G^\circ\times G_{\rm sc}\to G$. Its kernel is finite and the
Galois defects of lifts of rational points are finite-valued cocycles.
The rational image has finite index by local finiteness of such cocycles.
On restricting to $N(F)$, the central factor lies in $Z_N(F)$, so the
other factor has its lift in $P(F)$. The statement does not require
surjectivity on rational points.
