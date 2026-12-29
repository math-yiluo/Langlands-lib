# The inclusion of covering Levis

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, pp. 153–154, uses the inclusion of the covering Lie algebras in (4). This module constructs the group map and proves compatibility with the central translation of §4.4.

Given $H\to M\to G$, start with the preimage of $H$ under the simply connected cover of the derived group of $G$. Assume $M$ is a split-torus centralizer in $G$. `exists_outer` takes the preimage of $M$ in the same cover. The smaller preimage maps into it by containment of subgroup functors. Pulling back again along this inclusion and using the commutative square for the larger group shows that the smaller preimage is the full inverse image of $H$ inside the larger one. Cancellation of the embedding of $M$ gives commutativity of the remaining square.

`Outer.lift` takes a decomposition of $x\in\mathfrak h(F)$ into an image from the covering Lie algebra and an ambient central term, and includes both summands. The image in $\mathfrak g(F)$ of the central term is unchanged. `Outer.shift` identifies the two composites on every covering Lie vector by differentiating the square and using linearity.
