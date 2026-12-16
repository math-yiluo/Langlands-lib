# Character matching on the compact elliptic torus

This is an internal norm calculation for the real setting of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix E.1 (`agikms-2410-13504-v3-pdf`). The motivation is Kaletha–Mezo, Proposition 5.1.1 and the construction on pp. 35–36, especially the proof of Lemma 5.2.5 (`kaletha-mezo-2605-06922-v1-pdf`). For the trivial kernel character the latter uses the extension with trivial action on the component subgroup for the trivial label. We study that normalization at the level of continuous characters of the torus, before passage to a discrete series representation. The module does not evaluate the Tate–Nakayama pairing, identify the lift with a pinned one, or perform the sign correction on the ambient group.

## The identity

Set $T=(S^1)^{m+1}$, with the nonidentity element of $A=\{\pm1\}$ acting on $T$ by inversion of the last coordinate. For a tuple $k$ of $m$ natural numbers set $\lambda=(k,0)$, $\rho=(m,m-1,\ldots,0)$ and $b=\lambda-\rho$ with subtraction in the natural numbers. For any such $b$, write $\xi_b(t)=\prod_i t_i^{b_i}$. On complex points $z$ of the torus the norm $N(z)$ has entries $z_i/\overline{z_i}$, since the Galois action is conjugate inversion. Let $q:C\to A$ be any surjective group homomorphism.

`RealEllipticCharacterStatement` asserts that there exists a unique bijection $E$ from complex characters $r$ of $C$ trivial on $\ker q$ to continuous characters of $T\rtimes A$ extending $\xi_b$ such that for every such character $r$, every $s\in C$ and every $z$ one has
$$
r(s) E(r)(N(z),q(s)^{-1})=\prod_i\big(\phi_b(z_i)\big)_{T,i}.
$$
Here $s\in C$ and $\phi_b$ is the shifted Weil section. Each $z_i$ is viewed in the complex subgroup of the real Weil group, and the factor is coordinate $i$ of its dual torus part. The identity uses opposite components. The intended construction factors $r$ through $q$ and uses the resulting character of $A$ on the component subgroup.

## Results proved in the module

* `ellipticNorm_surjective` takes square roots by halving arguments on each circle. Conjugation of a point on the circle is its inverse. Thus the norm of this tuple of roots is the original point. `ellipticCharacter_pullback` identifies the product on the right with $\xi_b(N(z))$ by the coordinate formula for the Weil section. Surjectivity gives `ellipticCharacter_unique`.
* If $b$ is zero on the last coordinate, the character is invariant under the outer action. `ellipticExtensions` uses `extendLine` to extend by a chosen component character. Restriction to the component subgroup inverts this construction by the decomposition $(t,a)=(t,1)(1,a)$.
* `restoreElliptic` uses the same component character for $b$ and $\lambda$. When $k$ is strictly decreasing and positive, `torusRho_le` shows subtraction is exact. `restoreElliptic_apply` then identifies this operation with tensoring by $\xi_\rho$ extended trivially on $A$.
* For any matching satisfying the identity, `MatchesElliptic.component` cancels the connected value to obtain $E(r)(1,q(s))=r(s)$. Thus simultaneous twists by a character of $A$ agree by surjectivity of $q$. After restoring $\rho$, `MatchesElliptic.restored` gives the identity on all $t\in T$ with right side $\xi_\lambda(t)$ in the decreasing positive case.
* `RealEllipticCharacterStatement.torus` specializes the assertion to $C=\{\pm1\}^{m+1}\times A$ with projection to $A$. For the full orthogonal parameter centralizer, `HasTorusCentralizer.component_surjective` uses the image of $(1,a)$ to lift $a$. The conditional result `RealEllipticCharacterStatement.of_stable` applies the matching assertion to this projection at the weights given by `RealTorusCentralizerStatement.of_stable`, retaining its hypotheses on the lift, block and parameter comparisons.
