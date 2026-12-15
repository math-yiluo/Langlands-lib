# Regularity of a regrouped permutation sum on an interval strip

`DatumGramContour.exists_regular_regrouped_strip` combines transposition cancellation with coefficient bounds, as a sufficient criterion for moving a grouped sum in the interval method of Mœglin and Waldspurger (1989, §§III.2, III.5–III.6). It applies to a smooth compactly supported profile and a height interval chart matching the block ranks.

Write $P_0$ and $P_1$ for the equality and difference-one products on the ambient parameter space. Assume `HasPermutationCancellation` on an open set $U$. A complex differentiable map $\gamma$ takes the open set $V$ of block parameters to $U$, with $(P_0\circ\gamma)Q=(P_1\circ\gamma)T$ and $T$ complex differentiable on $V$. Then `exists_measurable_restriction` gives a holomorphic function $G$ on $V$ agreeing with $Q\sum_j f_j(\gamma)$ wherever $P_1(\gamma)\ne 0$. It is extended by zero outside $V$ for measurability.

For the decay estimate the theorem assumes a fixed direction $v$ along which each selected difference in $P_1\circ\gamma$ is affine with fixed nonzero slope. `HasTransverseCoordinateLine.factor` gives
$$
P_1(\gamma(s+zv))=A\prod_{p\in S}(z-q_p(s)),
$$
where $A$ is the nonzero product of slopes. The discs $s+zv$ for $|z|\le |S|R$ about the strip parameters $s$ must lie in $V$ for some uniform $R>0$. Away from the zeros, the term $(P_1\circ\gamma)Q(f_j\circ\gamma)$ must factor as the Laplace weight times a coefficient $c_j$. The coefficients are assumed polynomially bounded on those discs in the original imaginary centre coordinate.

The restriction of $G$ to the strip is measurable and differentiable on every complex slice by composition. On each auxiliary disc, multiplication by the monic product yields the expansion with coefficients $A^{-1}c_j$. The shifts range over a compact image of the closed disc. Applying `HasClearedLaplaceExpansion.regular` proves `IsRegularIntervalStrip` for the grouped extension. The hypotheses on the individual terms and the cancellation signs require separate verification in an application.
