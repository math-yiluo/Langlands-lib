# Real characters on the group of rational classes

This is a cohomological reduction for the inversion of regular rows in the real simultaneous transfer problem of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.4.9, I.4.13 and I.5.7–9. The sign test below is derived from the real Galois group and the definition of the row shifts in `KRowShifts`.

For a group of order two acting on an abelian group and a locally constant cocycle $z$, put $u=\prod_\tau z(\tau)$. Reindexing the product by left multiplication gives
$$
z(\sigma)^2\,\sigma(u)=u.
$$
Thus $u$ identifies the square of the cocycle with the trivial cocycle. The real algebraic closure is isomorphic over $\mathbb R$ to $\mathbb C$, so the Galois group has order two. In particular `KFrame.class_mul_self` gives $x^2=1$ on the subgroup of centralizer classes labeling the rational orbits. This argument does not require connectedness of the commutative centralizer.

Every complex character $\chi$ on this subgroup then satisfies $\chi(x)^{-1}=\chi(x)$ and $\chi(x)\in\{1,-1\}$. For a family of regular rows with common column representatives, `KDiagram.OrbitRows.SignSeparation` asks for each $x\ne1$ for a character with $\chi(x)=-1$ that acts by shifts from every row. By `signSeparation_iff` this is equivalent to `Separates`, since $-1\ne1$ in $\mathbb C$. Existence of the prescribed shifts is still a condition on the family of factors.
