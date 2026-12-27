# Semisimplicity and strong regularity under comparison

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.1.3, p. 5, characterize semisimplicity by a preserved geometric Borel pair. For such a point strong regularity requires an abelian centralizer with torus identity component. `RegularTransportStatement` records the invariance of these conditions needed to compare geometric classes across components in I.1.11, pp. 16–17.

Let $E:G\to H$ be an isomorphism of group schemes over a field $F$. In left coordinates write $x,y$ for points with twists $\alpha,\beta$. Assume that $E$ intertwines $\operatorname{Int}(x)\alpha$ with $\operatorname{Int}(y)\beta$. Then the `TwistedSemisimple` predicates are equivalent. An inclusion $i:Z\to G$ represents the full fixed subgroup of the first adjoint action exactly when $E\circ i$ represents the fixed subgroup of the second. Existence of a `SemisimpleModel`, and likewise of a `RegularModel`, is equivalent on both sides.

These are the predicates and centralizer models of `SimultaneousTransfer.Source`. The assertion transports a smooth affine centralizer model whenever one exists. It makes no smoothness assertion for a general fixed subgroup.
