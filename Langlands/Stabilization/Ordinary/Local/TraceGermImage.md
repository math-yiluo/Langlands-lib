# Exact image of ordinary and stable support filters

`TraceGermImageStatement` expresses the lifting and stability steps in Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.2.2, pp. 261–262, and II.2.8–9, pp. 271–273, as equalities of filters. The application is the detection of singular conditions after the Shalika reductions in Arthur, *A stable trace formula III*, §3, (3.4), p. 31, and (3.7), p. 36.

Use the ordinary orbital quotient $A$ of a rational Levi family at a finite place of a number field, convergent coherent orbital measures, and the stable rows $s$ with the weight ratios of `stableCoefficients`. Let $R$ denote the ambient strongly regular locus. Choose a compact set $C$ of trace parameters of algebraic matrix representations trivial on the prescribed center. Assume the ordinary test quotient at $C$ is finite dimensional. The dual of this quotient equals the subspace $L$ of finite sums of distributions supported at individual trace fibers in $C$.

Let $g$ be any Shalika representative. The filter `nearIn` restricts proximity of supports to a set $X$ of distributions. Write $S$ for `stableDual`.

* If $X$ contains the span of ordinary evaluations on $R$, then $g$ sends `nearIn` to the principal filter of $L$.
* If $X$ contains the span of stable rows on $R$ and $X\subseteq S$, then $g$ sends `nearIn` to the principal filter of $L\cap S$.

Thus for any condition $P$, eventual truth of $P(g\gamma)$ as $\gamma$ ranges over $X$ with support near $C$ is equivalent to truth of $P(\tau)$ for every $\tau$ in the respective target. The assertions concern trace fibers. They require neither an identification of each fiber with a unique semisimple class nor a choice of basis for the singular distributions.
