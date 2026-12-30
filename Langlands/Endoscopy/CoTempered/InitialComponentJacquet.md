# Jacquet comparison for two positions of the Levi

`InitialComponentJacquetStatement` transfers the induction isomorphisms in `RationalAssembledInside` and `RationalMatchedMate` to normalized Jacquet objects. This internal result is motivated by the Aubert comparisons for the initial case of AGIKMS, arXiv:2410.13504v3, Lemma 7.2.2 and §7.3, printed pp. 122–129.

Let $G$ be a locally compact nonarchimedean group, $K$ an open subgroup with index-two data $D$, and $M$ a subgroup of $G$. Take a rational realization $E$ of $K$ over a nonarchimedean local field and an opposite chart $P$ for the two parabolics $R,Q$ with Levi $M$. Assume the unimodular modulus condition on both unipotent radicals. Let $m$ match $E$ with the family of terminal data $C$ on $D$. Write $A$ for `m.assembled` and $J_R,J_Q$ for the normalized Jacquet functors.

For a finite-length smooth complex representation $X$ of $G$, the following comparisons hold.

* Suppose $M\le K$. Let $B$ be the connected Aubert functor of the realization `P.insideLevi`. If $J_R X$ and $J_Q(AX)$ have finite length, then $J_Q(AX)\simeq B(J_R X)$.
* Suppose the distinguished involution of $D$ lies in $M$ and take locally compact nonarchimedean structure on $K\cap M$ in $M$. Fix a match of `P.pairLevi` with terminal data for the induced index-two data in $M$. Write $B$ for the resulting assembled functor and $T$ for the quotient sign twist determined by `orientationSign C.action.a P.exterior`. If $J_Q X$ and $J_R(TAX)$ have finite length, then $J_R(TAX)\simeq B(J_Q X)$.

Both conclusions assert existence of an isomorphism of smooth representations of $M$.
