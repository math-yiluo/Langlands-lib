# Rational orbit representatives in a matrix fiber

`Langlands.Endoscopy.Tempered.MatrixTransversalStatement` gives the
orbit and polynomial inputs to `MatrixKernelSlicesStatement`. It is an
auxiliary result for the comparison of regular coefficients in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local Intertwining Relations and
Co-tempered A-packets of Classical Groups*, arXiv:2410.13504v3, Appendix
D.4, pp. 188–189. The matrix formulation comes from expressing the
rational Lie orbits used by `LieKernel` in the coordinates of a slice.

Let $G$ be an affine group scheme locally of finite type over a field $F$
of characteristic zero. Let $K$ be an algebraic closure of $F$ and $E/F$
a field extension. Write $C_x$ for the set of rational Lie algebra
elements conjugate to $x$ over $K$. Suppose $X_j$, $j\in\mathrm{Fin}(m)$,
meet each $G(F)$-orbit in $C_x$ exactly once. Each $X_j$ is regular in
the sense of `LieKernel.Regular`, with nonzero Lie discriminant and full
centralizer represented by a maximal torus.

Let $Z$ be an $F$-subspace of the square matrices over $E$ on a finite
index set $I$. Suppose $H$ acts on $Z$ and $L:\mathfrak g(F)\to Z$
is surjective. Assume the following identities for maps $b:G(F)\to H$
and $\chi:Z\to B$ with $B$ any type.

$$
 L(\operatorname{Ad}(g)z)=b(g)\cdot L(z),\qquad
 \chi(L(z))=\chi(L(x))\ \Longleftrightarrow\ z\in C_x .
$$

Let $\rho$ be an $n$-dimensional matrix representation of $G$ over $F$.
Suppose $T$ is a matrix over $E$ with $n$ rows and columns indexed by
$I$, such that $A\mapsto TA$ is injective on square matrices on $I$ and
$$
 T L(z) = d\rho(z)_E T
$$
for every rational $z$. Here the subscript denotes entrywise extension
of scalars. The sizes of the two square matrices can differ.

Then $m>0$, rational conjugacy between $X_j$ and $X_l$ forces $j=l$,
and each $L(X_j)$ is annihilated by a separable polynomial over $F$.
All $L(X_j)$ have invariant $\chi(L(x))$, and every $y$ with this
invariant equals $h^{-1}\cdot L(X_j)$ for some $j$ and $h\in H$.
Separation is asserted for the original rational orbits. The hypotheses
do not require the map $b$ to be onto.
