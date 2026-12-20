# Arthur's determinant on the moving central directions

`ArthurDeterminantStatement` relates (3.2.5) of Arthur, *The Endoscopic Classification of Representations*, p. 136, to the [matrix definitions](Global.md). For $U=Z(\widehat G)^\Gamma$ put $\kappa_G=(U^0)^{\widehat\theta}$. Let $X$ be the character lattice of $U^0$, $d=\theta-1$ on $X$, and $S$ the saturation of $dX$. Write $Q$ for the quotient of $U^0$ by the identity component of $\kappa_G$. Its character lattice is $S$, as in the [restriction construction](Kappa.md).

The statement gives an evaluation isomorphism $e$ from the actual matrix subgroup $\kappa_G$ to the fixed characters of $X$. For restriction $r$ from these characters to $Q^{\widehat\theta}$ it asserts
\[
 \ker(r\circ e)=\kappa_G^0,\qquad
 j=|\pi_0(\kappa_G)|\,\xi,\qquad
 \xi=[Q^{\widehat\theta}:\operatorname{im} r].
\]
Both $j$ and $\xi$ are positive. Here $j$ is the rational absolute determinant whose real image is $|\det(1-\theta\mid X_{\mathbb R}/\ker d_{\mathbb R})|$. This is the [quotient presentation](Determinant.md) of the absolute determinant on the moving directions $\mathfrak a_{G^0}^G$ in Arthur's notation.

The equality $j=|\pi_0(\kappa_G)|$ is equivalent to surjectivity of $r$. If $\theta=1$, if $d$ is injective, or more generally if $\ker d+S=X$, the statement gives surjectivity and a surjective homomorphism $\kappa_G\to Q^{\widehat\theta}$ with kernel $\kappa_G^0$. Thus in these cases passing to components identifies the group with the fixed points of the quotient, and the order is the real absolute determinant. Taking inverses gives (3.2.5). This covers the identity and the inversion action on the connected fixed centre in the principal cases on p. 136. The [two-factor exchange](Determinant.md) illustrates why the lifting condition matters for a general triplet.
