# Compact profiles on the selected discrete inducing space

`InducedBoundStatement` concerns the Hilbert space of a discrete inducing
parabolic, with its right action at parameter zero. Fix a character
$\nu$ of the archimedean enveloping center and two adelic subgroups
$U,T$ with spherical data $c$. Take the closed span of the isotypic
parts selected by these data in `selectedSubspace`. In particular the
selection requires the character $\nu$ on smooth vectors of the selected
irreducibles. The use of a closed span matters because the compact
profile condition concerns vectors of the completion.

For any real reductive realization of the infinite adelic group, let
$K$ be its maximal compact subgroup. For each open subgroup $J$ of the
finite adelic points there are $e\in\mathbb N$ and $C\ge 0$ with the
following property. Let $E$ be a finite-dimensional space of complex
functions on $K$. Every subspace $Y$ of the selected space fixed by $J$
such that $k\mapsto\ell(\rho(k)y)$ belongs to $E$ for all $y\in Y$ and
all continuous linear functionals $\ell$ is finite dimensional and satisfies
$$
\dim Y \le C (\dim E)^e.
$$
Here $\rho(k)$ uses the infinite adelic inclusion. No bound uniform in
the character or finite level is asserted.

This is a derived estimate for the proper terms in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.5.1, pp. 1204–1206. It uses the same profile criterion
`HasPolynomialProfileBound` as the canonical discrete space. The
selection subgroups need no further restrictions for this assertion.
