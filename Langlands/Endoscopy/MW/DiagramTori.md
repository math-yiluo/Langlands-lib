# Descent of the tori of a diagram

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.10, pp. 13–14, require that the two tori of a diagram and
the transported morphism between them be defined over the ground field
(conditions 4 and 5). This is also the morphism used in the perturbation
on p. 15.

`DiagramToriStatement` recovers these objects from `SpaceNorm.GraphDescends`.
Let $F$ have characteristic zero and take a geometric `NormChart` for a
twist over $F$ and a geometric target twist, with both groups affine over
$F$. For geometric conjugators $x,y$, suppose the graph in the product of
the groups is stable under Galois conjugation. Then there is a
`SpaceNorm.DiagramTori` over $F$. Its inclusions $i:T\to G$ and $j:U\to H$
are maximal tori, and $f:T\to U$ is a group scheme morphism. Over the
algebraic closure it comes with isomorphisms $c,d$ to the two pinned tori.
Writing $i_P,i_Q$ for the pinned inclusions, the required equalities of
morphisms are

$$
i_{\bar F}=\operatorname{Int}(x^{-1})\circ i_P\circ c,\qquad
j_{\bar F}=\operatorname{Int}(y^{-1})\circ i_Q\circ d,\qquad
f_{\bar F}=d^{-1}\circ\xi\circ c.
$$

This is a descent implication derived from the point formulation of the
diagram. The two projections of the graph recover the two transported
tori since $\xi$ is surjective on geometric points. The graph determines
the map between them. No regularity or choice of matching points is
needed for this implication.
