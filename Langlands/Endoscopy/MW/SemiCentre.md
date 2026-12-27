# Semilinear transport of twisted centres

The geometric centre $Z(\widetilde G)$ of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.1.2, p. 4, is obtained by taking pinning-preserving origins modulo twisted conjugation by the ordinary centre. The Galois comparisons of I.1.2 and I.1.11, p. 16, involve both a scalar change and an inner correction of the pinning. `SemiCentreStatement` is a transport lemma for this situation.

Take left coordinates with twists $\alpha,\beta$ and a geometric group isomorphism on points $f$ carrying the first pinning to the second semilinearly. `TwoSided` requires that the space map $F$ satisfy $F(xy)=f(x)F(y)$ and $F(x\alpha(y))=F(x)\beta(f(y))$. The lemma gives a bijection on the pinned fibres with point map $F$, and a unique equivalence on their quotients represented by $F$. Here `Represents` specifies the value on every representative.

If $\operatorname{Int}(v)\circ f$ also carries the pinnings for the same field automorphism, then $v$ is central in the target group of points. Replacing $F(x)$ by $vF(x)\beta(v)^{-1}$ therefore represents the same function on the quotient. The statement assumes the aligned group map and does not select it.
