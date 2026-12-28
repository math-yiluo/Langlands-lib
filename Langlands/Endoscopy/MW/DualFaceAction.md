# Restriction of a pinned matrix action to a dual Levi

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.3, p. 60, (1) and the next paragraph identify the dual Levi
and endow the ambient dual group with a pinned action stabilizing the
standard pair. `Langlands.Endoscopy.MW.DualFaceActionStatement` expresses
the compatibility of the two pinned actions in matrix coordinates.

Let $f$ be a standard face with lattice map $u$ on cocharacters. Write
$j:\widehat M\to\widehat G$ for a closed embedding representing the
centralizer of a dual cocharacter $x$ and inducing $t\mapsto t\circ u^{-1}$
on the canonical dual tori, as in `DualFaceStatement`. Take any closed
matrix representation $R$ of $\widehat G$, set $S=R\circ j$, and write
$A=R(x(\mathbb C^\times))$. Then $S$ is a closed embedding and its
image on complex points is the centralizer of $A$ in the image of $R$.

Suppose the star action of $\sigma\in\mathrm{Gal}(K/F)$ fixes $x$ on
the original character lattice. Any matrix $g$ implementing the ambient
pinned dual action of $\sigma$ centralizes $A$. There exists a point
$y\in\widehat M(\mathbb C)$ such that $S(y)g$ implements the pinned
dual action of $\sigma$ for the Levi. The correction belongs to the
Levi itself, so the matrix stays in the same Levi coset.
