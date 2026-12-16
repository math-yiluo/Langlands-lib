# An elliptic maximal torus for local duality

Let $G$ be quasi-split over a nonarchimedean local field $F$, with separable
closure $K$. A `Choice F G` includes a maximal $F$-torus $T$ of $G$ and a
simply connected cover of its derived group. Write $U$ for the inverse image
of $T$ in that cover. For this choice `IsEllipticChoice` means that
$X_*(U_K)^{\operatorname{Gal}(K/F)}=0$. This tests the semisimple directions
alone, so it also applies in the presence of a split central torus.
`LocalEllipticTorusStatement` asserts existence of such a choice.

The criterion comes from the elliptic torus step in Kottwitz, *Stable trace
formula. Elliptic singular terms* (1986), proof of Theorem 1.2, p. 370. The
vanishing there is expressed on the character lattice of the dual of $U$,
which is the cocharacter lattice used here. That step uses a $p$-adic
field. This is a separate existence statement including equal characteristic
and ramified quasi-split forms. It is motivated by twisting a torus in a
rational Borel by a Weyl cocycle for which the twisted Frobenius has no fixed
vectors on the inertia-invariant coroot space. Realizing the twist as an
actual torus in $G$ is part of the assertion's mathematical content. No
cocycle, realization or vanishing result is assumed as an input.
