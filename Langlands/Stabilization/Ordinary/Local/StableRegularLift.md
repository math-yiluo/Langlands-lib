# Lifting stable distributions by ambient regular evaluations

`StableRegularLiftStatement` gives a local span identity for the stable projection. It implements the regular lifting argument of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.2.2, pp. 261–262, on the ordinary orbital quotients used for the stable germ comparisons in Arthur, *A stable trace formula III*, §3, (3.5)–(3.7).

At any place of a number field, take local test data for components embedded as rational Levis, convergent coherent measures, and a choice of representatives for stable summation. Write $A,B$ for the ordinary and stable orbital spaces, and $T$ for a transfer realizing `stableRows`. The transpose $T^*$ regards a stable functional as an ordinary one. The projection exists by `StableOrbitalMatchingStatement`.

Let $p$ be a componentwise continuous parameter on the strongly regular Levi points, constant on geometric classes within each component. Fix a parameter value $c$ and use the filter $L$ obtained by pulling back its neighborhood filter. Write $R$ for the points strongly regular also in the ambient group. For either space $X$, write $E_X(W)$ for the span of evaluations on $W$, and $D_X(L)$ for the annihilator of tests vanishing along $L$.

Assume the ordinary local test quotient at $L$ is finite dimensional. Then the stable local test quotient is finite dimensional. Given any ordinary germ representative $g$ and $U\in L$, there is a neighborhood $V$ of $c$ with $p^{-1}V\subseteq U$ such that for $W=p^{-1}V\cap R$,

$$
T^*E_B(W)\subseteq E_A(W),\qquad
 g(T^*E_B(W))=T^*D_B(L).
$$

Thus the same neighborhood works for the entire local stable dual. Even the individual rational terms of the lifts can be taken in the specified ambient regular locus. The assertion uses the stable local quotient defined by this filter. Identifying its dual with all globally stable ordinary distributions supported at the fiber is a separate issue. No separation of semisimple classes by $p$ is assumed.
