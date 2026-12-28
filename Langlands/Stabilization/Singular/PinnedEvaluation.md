# Pinned evaluation and matching on the root kernel

For fields $F\subset K$ with $K$ a Galois separable closure, let $M$ be `DiagramPinned` over $F$ with pinning over $K$, connected reductive underlying group $G$, rational chamber and pinning torus $P$ maximal over $F$. Write $X$ for the geometric character lattice of $P$ and $Q\subset X$ for the root lattice.

`IsPinnedEvaluation` says that a homomorphism $l:\mathrm{Hom}(X,K^\times)\to G(K)$ sends $p$ to the image of a split torus point $t$ with $\chi(t)=p(\chi)$ for every $\chi\in X$. `PinnedEvaluationStatement` gives existence, uniqueness, injectivity and image exactly $P(K)$ inside $G(K)$.

For any maximal $F$-torus $i:T\to G$, the statement gives a conjugation $g$ carrying $T_K$ to $P_K$ with isomorphism $c$ and matching cocharacter coordinates inverse to postcomposition by $c$. For every Galois extension $E/F$ in $K$ splitting both tori, use the resulting `LieGeometricCoordinates.twist` and pull the two actions back to $\mathrm{Gal}(K/F)$. Then $l$ is equivariant for the pinned action. For pinned lattice points $p$, read their underlying character values in the original coordinates of $T$ and denote the resulting point by $t_p$. Then

$$l(p)=g\,i(t_p)\,g^{-1}.$$

If the character values are one on $Q$, then $l(p)$ is central in $G(K)$ and $i(t_p)=l(p)$.

This derives the common central inclusion used in the matching-torus reduction of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), Proposition 7.5, pp. 387–389. It uses the character coordinates and the geometric root kernel description of the center. Integral position is a separate issue.
