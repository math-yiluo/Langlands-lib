# The first-factor sign from ambient coroot lengths

`Langlands.Endoscopy.Tempered.WhittakerLengthSignStatement` makes the change of splitting in AGIKMS, Appendix D, proof of Lemma D.3.1 (arXiv:2410.13504v3, pp. 186–187) explicit for the first factor of an ordinary Lie diagram.

Take a nonarchimedean local field $F$ of characteristic zero with algebraic closure $K$ and an `OrdinaryContext` for affine locally finite type groups $G,S,H$, with $S$ connected reductive. Assume the pinned torus on the simply connected derived cover of $S$ is affine. Write $\pi$ for the geometric differential from the cover to $S$. Let $B$ be a bilinear form on the geometric Lie algebra of $S$ invariant under $S_K(K)$. A rational vector on the cover has geometric image $Y$ in the sum of the negative simple root spaces, with $B(\pi X_j,\pi Y)=1$ for every pinned simple vector $X_j$.

There is a rational splitting on the cover whose simple vectors are

$$
\frac{B(\pi H_j,\pi H_j)}{2}X_j
$$

for the pinned coroot vectors $H_j$. Use it in place of the original cover pinning. For any diagram and factor choice $c$ in this changed context, take a finite Galois-compatible root datum $P$ of the geometric maximal torus of the $S$-chart. Write $R$ for its root set. Assume membership of a root in $R_H$ is detected by the value one of $c.s_T$ on its coroot, and take $\chi$-data on $R$. Let $l$ be any unit-valued function on the character lattice that at each root equals half the $B$-self-pairing of the corresponding coroot vector in $S$.

An original factor choice $c_0$ exists with the same $a$-data and $s_T$ and with $I(c_0)=I(c)\epsilon$. The sign $\epsilon$ is the product over symmetric Galois orbits in $R\setminus R_H$, using $+1$ when $l$ at the chosen representative is a root norm and $-1$ otherwise. Thus only the lengths on $S$ enter the sign.
