# Distance additivity for the actual parabolics

`chamberDistance` converts the sign condition for three twisted chambers $P,Q,T$ into the inclusions for the radicals and opposite radicals used in `IsDistanceAdditive`. The argument uses the integral cocharacters of `ChamberValuation` and the root criterion `RelativeRoot.dynamicUnipotent_inf_le_of_positiveRoots`.

Choose regular rays $(x,d),(y,f),(z,g)$ in the three chambers. Suppose a relative root $\alpha$ is positive at the two endpoint presentations but fails to be positive at the middle one. By `Ray.pos_iff` and genericity the integers
$$
m=-\alpha(f),\qquad n=\alpha(d),\qquad k=\alpha(g)
$$
are positive. The two rays with heights $X=mx+ny$ and $Y=mz+ky$ then have cocharacters annihilated by $\alpha$.

No root vector $\beta$ with nonzero restriction to the height space can annihilate both $X$ and $Y$. Indeed its pairing with $y$ is nonzero, so the two equations would force both endpoint signs to agree and to differ from the middle sign. This contradicts the given condition on membership in the three positive sets. Consequently each active root rules out at most one natural number $j$ for regularity of $X+jY$. Finiteness gives a common allowed $j$. The sum is again the height of a ray with cocharacter annihilated by $\alpha$, contradicting `Ray.generic`.

Thus positivity at both endpoints implies positivity in the middle. Applying this also to $-\alpha$ gives the same implication for the opposite cocharacters. The two applications of the root criterion yield the required inclusions on rational points.
