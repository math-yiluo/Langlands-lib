# Restricting the inner comparison to the Levi

In §5.2 of Waldspurger, *À propos du lemme fondamental pondéré tordu*,
p. 148, the comparison from $G_\eta$ to $\bar G$ carries $M_\eta$ to
$\bar M$. The Galois correction lies over the Levi, since it preserves
the parabolic and the Levi. This module derives the restriction at the
level of the groups from a rational direction defining the parabolic.
It works with inner automorphisms directly and does not choose lifts
to the simply connected cover.

`DiagramAmbientRestriction` takes a rational cocharacter $x$ of the
connected fixed torus, dominant in the original coordinates, whose
projection is central on the endoscopic side. The field `original`
expresses $M_\eta$ as the centralizer of $x$ in $R=G_\eta$. The two
geometric comparisons are inner and agree with the torus charts.
The right comparison is given on all of $R$.

## Rationality in the new coordinates

The second chart gives `y` by applying its inverse to the scalar extension
of $x$. `transport_direction` identifies its inclusion in $\bar G$ with
the image of $x$ under the right comparison. With the lattice comparison
and the identification of the quotient maps, `projection` relates the
projection of this direction through the first chart to the projected
rational cocharacter. Centrality makes the inner correction on that side
act trivially. Hence the projection is central and fixed under the
pinning action.

For `fixed`, positivity from `DiagramParabolicLift` gives dominance in
the new coordinates. Diagram transport fixes the projection after the
Weyl correction. Injectivity on the fixed lattice and then injectivity
of the ambient lattice map yield the corrected equality for `y` itself.
Uniqueness of the dominant representative removes the Weyl correction.
The rational chamber hypothesis then identifies the resulting action
with the Galois action on cocharacters.

## The restricted embedding

`restrict` first transports the represented cocharacter centralizer by
base change and the ambient isomorphism. For each Galois element,
naturality of cocharacter transport and rationality at both ends show
that the inner discrepancy fixes the original direction. It therefore
comes from a point of the represented centralizer. Functoriality of
conjugation gives the discrepancy of the restricted embedding.
`comparison` packages this embedding and `direction` supplies the
resulting `DiagramRationalDirection`.
