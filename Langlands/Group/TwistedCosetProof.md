# Descent of twisted fixed cosets

`Langlands.TwistedCoset.descent` proves [DescentStatement](TwistedCoset.md) for a group $G$ with automorphism $\sigma$ and a subgroup $K$ satisfying $\sigma(K)\subseteq K$. Write $R=G^\sigma$ and $L=R\cap K$. The proof uses the assumed solvability of $k\sigma(a)=a$ in $K$ for each $k\in K$.

This is the group calculation in Ngô Bảo Châu, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), Publ. Math. IHÉS **111** (2010), Lemma 8.2.6 on p. 144 and the proof of Proposition 8.2.5 on pp. 144–146. The elements $j,b$ play the roles of $j_\xi,g_\xi$ on p. 145. The map `translateRational` runs from the rational cosets to the twisted fixed cosets, inverse to the change of variables $g'=g_\xi^{-1}g$ there. The result concerns the actions before the quotient by the integral centralizer and the volume calculation on p. 146.

## Representatives and the integral test

If $j\sigma(g)K=gK$, then $k=g^{-1}j\sigma(g)\in K$. In `fixed_iff` the Lang equation gives $a\in K$ with $j\sigma(ga)=gk\sigma(a)=ga$. Conversely, any representative satisfying the twisted equation gives a fixed coset.

Fix $b$ with $j\sigma(b)=b$. In `translate_bij`, the map $rL\mapsto brK$ lands in the fixed cosets since $j\sigma(br)=br$. Equality of two images implies $r_1^{-1}r_2\in K$ by cancellation, hence $r_1^{-1}r_2\in L$. For surjectivity, choose a corrected representative $g$. Both $\sigma(g)=j^{-1}g$ and $\sigma(b)=j^{-1}b$ hold, so $b^{-1}g\in R$ gives a preimage.

For a left $G$-action on $X$, a point $x$ and a $K$-stable set $U$, `locus_iff` shows that the test $g^{-1}\cdot x\in U$ is independent of the representative. Indeed, if $aK=gK$ and $a^{-1}\cdot x\in U$, then acting by $g^{-1}a\in K$ gives the test for $g$. The same reasoning applies to $L$ acting at $b^{-1}\cdot x$. Since $(br)^{-1}\cdot x=r^{-1}\cdot(b^{-1}\cdot x)$, the rational locus is the preimage of the geometric locus. This restricts the bijection to the integral test on both sides.

## Stabilizers and equivariance

Suppose $j$ fixes $x$ and commutes with every element of $G_x$. In `stabilizer_equiv`, conjugation $t\mapsto b^{-1}tb$ carries $R_x$ into $R_{b^{-1}\cdot x}$ because it transports the point fixed by $t$ and
$$
\sigma(b^{-1}tb)=b^{-1}(jtj^{-1})b=b^{-1}tb.
$$
Conjugation is an injective homomorphism. For $s\in R_{b^{-1}\cdot x}$, set $z=bsb^{-1}$. First $z$ fixes $x$, so $jzj^{-1}=z$. Now $j\sigma(z)j^{-1}=z$ implies $\sigma(z)=z$, giving the required preimage. This explains why the proof uses commutation with the full geometric stabilizer even before rationality of $z$ is known. Finally $b(b^{-1}tb)r=tbr$ gives equivariance on all cosets.
