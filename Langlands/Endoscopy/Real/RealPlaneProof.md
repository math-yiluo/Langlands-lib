# The positive angular weight of a real orthogonal Weil plane

`Langlands.Endoscopy.Real.realPlane` proves [`RealPlaneStatement`](RealPlaneStatement.md). Let $r$ be a two-dimensional complex representation of $W_{\mathbb R}$ in the given matrix coordinates. Assume irreducibility, orthogonal parity and continuity of all orbit maps. There is a unique positive integer $k$ for which the representation is equivalent to the induced model `twoDimensionalAction (planeCharacter k)`. Its inducing character is
$$
\eta_k(z)=(z/\bar z)^k.
$$
Thus **the index is $k$ and the angular weight is $2k$**.

This is a derived calculation for the orthogonal constituents in the real parameter setting of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix E.1, pp. 195–196 (`agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`). Those pages introduce discrete parameters for the even special orthogonal group and the centralizer in the full orthogonal group. The proof here concerns a single plane.

## Finding the index and the equivalence

`plane_eigencharacters` supplies a basis $b_0,b_1$ exchanged by the lift $j$. The complex subgroup acts on the two vectors by $\eta(z)$ and $\eta(\bar z)$, respectively. The continuous character $\eta$ is trivial at $-1$ and satisfies $\eta(\bar z)=\eta(z)^{-1}$. By `even_angular_weight` there is an integer $a$ such that $\eta(z)=(z/\bar z)^a$.

If $a=0$, both basis vectors are fixed by the complex subgroup. Their sum is nonzero by its first basis coordinate, and $j$ fixes it too. Every Weil element has the form $z$ or $zj$, so the orbit is a singleton. In `plane_character_nontrivial`, `FiniteIndexRestriction.span_orbit_eq_top` makes its span the whole plane by irreducibility, contradicting the dimension of a line.

Set $k=|a|>0$. Keep the basis for $a=k$ and exchange the vectors for $a=-k$. In the resulting order the eigencharacters are $\eta_k(z)$ and $\eta_k(\bar z)$. Write $c_0,c_1$ for the ordered basis. In `plane_equiv_of_basis` the linear isomorphism from the model to the plane is
$$
(x,y)\longmapsto x c_0+y c_1.
$$
It intertwines the complex subgroup by `twoDimensionalAction_ofComplex` and the lift by `twoDimensionalAction_j`, since $\eta_k(-1)=1$. The two normal forms in `cases_complex_j` give equivariance on the whole group. The inverse is the equivalence in the statement.

## Why the index is unique

`index_of_plane_equiv` takes any equivalence to the model of index $l$ and evaluates it on the original vector $b_0$. Its image $(x,y)$ is nonzero. If $x\ne 0$, cancellation in the first coordinate of the intertwining identity gives $\eta(z)=\eta_l(z)$ for every $z$. If $x=0$, then $y\ne 0$ and cancellation in the second coordinate gives $\eta(z)=\eta_l(\bar z)=\eta_l(z)^{-1}$.

For integers $a,b$, `angular_index_eq` recovers $a=b$ from equality of the corresponding quotient powers. On the unit circle $t/\bar t=t^2$, so equality forces $t^{2(a-b)}=1$ for every $t$. If $a\ne b$, the surjectivity in `Circle.isQuotientCoveringMap_zpow` provides a $t$ with $t^{2(a-b)}=-1$, a contradiction. The two coordinates therefore give $a=l$ or $a=-l$, and either yields $l=|a|$.
