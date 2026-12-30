# Real orbital measure in cocharacter coordinates

`RealRaoOrbitStatement` treats the exponential part of the orbit
measure calculation in Arthur, *The local behaviour of weighted
orbital integrals*, pp. 246–247. It uses the full coordinate space
and restricts the resulting invariant measure to a single real orbit.

Let $M$ be smooth affine over $\mathbb R$, with automorphism $\tau$.
Use $g^{-1}p\tau(g)$ for twisted conjugation. Let $\chi$ be a
cocharacter, $Q=P(\chi)(\mathbb R)$ and $W_j$ the sum of the adjoint
weight spaces of weights at least $j$. Take a compact subgroup $K$
with $M(\mathbb R)=QK$, a twisted point $z$ fixed by $Q$, and
$p=\exp(X)z$. The untwisted unipotent case takes $z=1$ and
$\tau=1$. Assume that $X$ belongs to a triple with semisimple element
$d\chi(1)$ and raising element $X$, or that both elements vanish.
Assume a nondegenerate symmetric Lie-invariant pairing $\beta$
preserved by $Q$, and an isomorphism $i:\mathbb R^\alpha\to W_2$.

For the bi-invariant Haar measure on $M(\mathbb R)$ and arbitrary
Haar measures on $K$ and $\mathbb R^\alpha$, consider the determinant
$J(x)$ of the form induced by $\beta([i(x),a],b)$ on $W_{-1}/W_0$
in the coordinates of `RaoForms.orbitPoly`. The statement gives a
closed embedding $E(x)=\exp(i(x))$ and a parameter above $X$ where
$J$ is nonzero. The image of
$$
dk\,|J(x)|^{1/2}\,dx
\quad\text{under}\quad(k,x)\longmapsto k^{-1}E(x)z\tau(k)
$$
is regular and invariant under twisted conjugation. Restricted to the
orbit of $p$, it agrees up to a positive scalar with the orbit image
$\rho$ of any compatible quotient measure for the real points of the
algebraic identity component of the centralizer.

In particular $\rho$ is finite on compact sets. Write $H$ for the real
points of the algebraic identity component of the twisted centralizer
of $p$. For a continuous unitary character $\omega$ trivial on $H$,
`weightedOrbit` sends $Hg$ to $\omega(g) f(g^{-1}p\tau(g))$.
If $\omega$ is nontrivial on $H$, `weightedOrbit` is identically zero.
In both cases, for a continuous test $f$ supported in a compact set
$L$ and bounded in modulus by $b$, this quotient integrand is
integrable with $L^1$ norm at most $\rho(L)b$.
This estimate concerns the character factor alone. The statement
does not introduce the Arthur weight or a discriminant.
