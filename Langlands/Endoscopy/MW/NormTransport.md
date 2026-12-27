# Comparing geometric norm charts

The correspondence in Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.1.8, p. 12, uses the quotient of the pinned torus of the source and its map to the endoscopic torus. In the component comparisons of I.1.11, pp. 16–17, the endoscopic space stays fixed. `NormTransportStatement` is the geometric change of source coordinates for the `NormChart` description of this correspondence.

Let $E:G\to H$ be an isomorphism and $s\in H(k)$ the image of a chosen origin in left coordinates. Suppose $E\alpha=\operatorname{Int}(s)\beta E$. The map $x\mapsto E(x)s$ intertwines twisted conjugation with the conjugating group elements transported by $E$.

For any chart $N$ with source twist $\alpha$ and target twist $\theta$, there exists a chart $M$ with source twist $\beta$ and the same target. `Carries` requires transport of the source pinning by $E$ and of the origin by the shifted map. It keeps the endoscopic pinning and origin. The automorphism on the source torus and the torus quotient map remain the same, expressed by heterogeneous equalities because the types depend on the pinnings.

The twist determinants agree, and the Weyl compatibility conditions are equivalent. For every target point $\delta$ and source point $x$, the relation for $(\delta,E(x)s)$ in $M$ is equivalent to the relation for $(\delta,x)$ in $N$. The two relative strong loci on the target agree. This transports a given geometric chart and makes no assertion that the shifted map descends to the ground field.
