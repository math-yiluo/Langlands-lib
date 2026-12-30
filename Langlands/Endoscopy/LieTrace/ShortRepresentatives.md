# Short representatives over a regular Cartan

`ShortRepresentativesStatement` gives the Lie algebra estimate used
to reduce the cutoff comparison to short representatives. The group
argument in Arthur, *A local trace formula* (1991), pp. 31 and 33,
uses Lemma 4.2 to translate the two orbital variables by torus elements.

Let $G$ be connected reductive over a nonarchimedean local field $F$ of
characteristic zero. Assume the rational Lie algebra has a nondegenerate
symmetric invariant bilinear form. Fix a matrix representation $\rho$ of
positive dimension, a regular semisimple $x$ with centralizer $T$ and
Cartan subalgebra $\mathfrak t$, and a compact set $K$ in the Lie algebra.
There is a constant $c>0$ such that whenever $z\in\mathfrak t$ is
regular semisimple and $\operatorname{Ad}(g^{-1})z\in K$, some
$t\in T(F)$ satisfies
$$
\sigma_\rho(tg)\le c\max\{1,-\log |D^G(z)|_F\}.
$$
Here $\sigma_\rho$ is `rationalHeight`, the logarithm of the rational
matrix norm, and the absolute value is residue normalized. The bound
is uniform in $z$ and $g$. This is an existence statement for each
coset and does not require a measurable choice of representatives.
