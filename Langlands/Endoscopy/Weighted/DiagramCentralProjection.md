# Central cocharacters under the matching diagram quotient

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.2,
pp. 147–148, starts with a diagram for the Levi and carries the
original parabolic to the connected centralizer. The following
integral map records a compatibility needed when using a defining
cocharacter of this parabolic on both sides of the diagram.

For `P : DiagramIntegralPair D ε`, let $S$ and $B$ be its rational
tori, with inclusions $s:S\to G$ and $k\circ b:B\to H$ into the reference
groups. Here $G$ and $H$ denote `D.G` and `D.H`, the groups on the
two sides of the Levi diagram. `DiagramIntegralPair.centralProjection`
is the $\mathbb Z$-linear map
$$
 \{x\in X_*(S)_F\mid sx\text{ is central in }G\}
 \longrightarrow
 \{y\in X_*(B)_F\mid kby\text{ is central in }H\},
 \qquad x\longmapsto\pi x.
$$
The lattices consist of cocharacters defined over $F$. Centrality is
tested on all schemes over the base.

The construction derives preservation of centrality from the Weyl
comparison in `DiagramReference`. Over an algebraically closed field
`central_of_normalizer` first passes from normalizer invariance on
points to equality of cocharacters using reducedness of the
multiplicative group and the torus embedding. For each root a Weyl
reflection negates that root while fixing the cocharacter. Invariance
of the integral pairing gives a zero pairing, so
`rootAnnihilatorCentrality` gives centrality.

Over the separable closure, which is algebraically closed here,
`normalizer_range` translates normalization to preservation of the
geometric torus image. In `quotient_fixed` each such target action
lifts through `D.weyl.lift` to a source Weyl action realized by
conjugation. A central source point is fixed under that conjugation,
and injectivity of the source torus embedding detects the equality
on the torus. Thus its quotient is fixed by every target normalizer
point. Applying the criterion gives `quotient_central`. Conjugating
both tori by the two diagram comparisons and descending through
faithful base change gives `DiagramIntegralPair.central`.

For the original parabolic direction,
`DiagramOriginalDirection.projected_central` applies this result to
the image of the fixed-torus cocharacter in $S$, using
`DiagramOriginalDirection.central`. The conclusion concerns the
whole group `D.H`, including elements outside the connected
centralizer of $\epsilon$.
