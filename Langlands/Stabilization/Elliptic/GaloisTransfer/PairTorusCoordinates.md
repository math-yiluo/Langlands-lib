# Regular rational coordinates on a torus

Let $K$ be a separable closure of a field $F$ of characteristic zero. Suppose a commutative group scheme $S$ becomes a split torus over $K$. Write $M=X^*(S_K)$ for its geometric character lattice. Given any finite family of nonzero characters $c_i$ in $M$, `PairTorusCoordinatesStatement` asserts the existence of a $\mathbf Z$-linear map $X:M\to K$ satisfying

$$
X(\sigma\chi)=\sigma X(\chi),\qquad X(c_i)\ne 0
$$

for all $\sigma\in\operatorname{Gal}(K/F)$, $\chi\in M$ and all indices $i$.

This auxiliary assertion arises in the torus realization step of the existence argument in R. Kottwitz, *Stable trace formula: elliptic singular terms*, Lemma 9.7, p. 396. Pulling roots back along a geometric identification of tori gives the family to avoid. The equivariance condition expresses rationality of the tangent vector in character coordinates.
