# Finite representatives for rational Lie classes with torus stabilizer

In §5.4 (3)–(5), pp. 153–154 of Waldspurger, *À propos du lemme
fondamental pondéré tordu*, a rational point of the stable class in the
smaller Levi permits a description of the indexing set by a cohomology
kernel. `RegularLieRepresentativesStatement` supplies the finite family
in the presence of such a point.

Take an affine group scheme $G$ locally of finite type over a
nonarchimedean local field $F$ of characteristic zero and an algebraic
closure $K$. Let $x\in\mathfrak g(F)$ have full centralizer represented
by a maximal torus $T$. `lieClassIndices` is the quotient of the
Galois-fixed part of the $G(K)$-orbit of $x$ by the fixed group,
using `StableOrbit.RationalClasses`. `lieClassPoint` takes the
transporter chosen for a class, acts on $x$ and descends the endpoint
to $\mathfrak g(F)$.

The assertion is that this quotient is finite and the resulting family
meets every $G(F)$-orbit in
$$
\{y\in\mathfrak g(F)\mid y\text{ is conjugate to }x\text{ over }K\}
$$
exactly once. This is a statement for a chosen base point. It does
not assert that an arbitrary geometric orbit has a rational point.

For finiteness, the cocycle $g^{-1}\sigma(g)$ of a transporter $g$
takes values in $T(K)$ and is trivial on the fixing subgroup of a
finite extension. Such classes form a finite set by local finiteness
of torus cohomology. Cohomologous cocycles give rationally conjugate
endpoints, which suffices for the finiteness of the orbit index.
