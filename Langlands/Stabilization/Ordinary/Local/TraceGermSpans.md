# Individual regular rows generate singular distributions

`TraceGermSpansStatement` concerns rational Levi embeddings at a finite place. Use convergent, coherent orbital measures, representatives for stable summation, and a parameter $p$ of traces of rational representations trivial on the prescribed centre. Let $C$ be compact and assume the local test quotient at $C$ is finite dimensional. Write $R$ for the Levi indices strongly regular in the ambient group. Let $L$ be the sum of geometric distribution spaces over the fibers in $C$ and $S$ its intersection with the annihilator of the stable kernel.

Take any representative $g$ of the ordinary Shalika germ satisfying `ShalikaRepresentative`. For every neighborhood $U$ of $C$ the vectors

$$
  g(\operatorname{ev}_i), \qquad i\in R,\quad p(i)\in U,
$$

span exactly $L$. Replace the evaluation by the stable orbital row at $i$. For every sufficiently small neighborhood the resulting span is exactly $S$. Shrinking matters because a representative can take values outside the stable subspace away from $C$.

Equivalently, to check that $L$ lies in a given subspace $N$ of the orbital dual, one may check membership in $N$ on each of the displayed vectors sufficiently near $C$. The corresponding criterion for $S$ uses the stable rows. In particular, $N$ may be the kernel of a difference of linear maps, or the inverse image of a stable subspace.

This is a consequence of the regular lifting and stability arguments in Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.2.2 and II.2.8–9, pp. 261–262 and 271–273. It formulates the determination by regular arguments needed in Arthur, *A stable trace formula III*, §3, after (3.4) and (3.7). It concerns the ordinary Shalika term and does not assume any weighted stabilization.
