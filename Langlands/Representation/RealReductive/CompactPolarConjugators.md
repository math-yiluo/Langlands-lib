# Local support of conjugation near a compact element

`RealReductiveGroup.exists_isCompact_conjugators` gives a uniform compact bound in the norm-one group on the elements $x$ with $x^{-1}yx$ in a prescribed compact set $S$, for $y$ near $b$. Here $b$ belongs to the maximal compact subgroup $K$ and has no nonzero fixed vector in the polar space of the norm-one group.

This is a consequence of the trace estimate in `PolarConjugationGrowth` and the Cartan decomposition (Wallach, *Real Reductive Groups I*, Lemma 2.1.5, p. 44 and Theorem 2.1.8(1), p. 46). On the unit sphere in the polar space of the norm-one group, the derivative of the trace quadratic at time one is positive for $b$ by the fixed-vector assumption. Compactness gives a positive lower bound, half of which still works for all nearby $y$ by joint continuity. This also covers the empty sphere. The trace quadratic has an upper bound on $K^{-1}SK$, so its growth along each ray bounds $‖Z‖$ whenever $\exp Z$ conjugates $y$ into $K^{-1}SK$.

More precisely, write $x^{-1}=k\exp Z$. Since $K$ belongs to the norm-one group, $Z$ is in its Lie algebra. Then $\exp Z$ conjugates $y$ into $K^{-1}SK$, so $Z$ belongs to the resulting closed ball. Taking the inverse of the product of $K$ with the exponential image of this compact ball and pulling it back to the closed norm-one group gives the desired compact set.
