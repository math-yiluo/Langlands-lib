# Levi subgroups in the rational covering charts

Waldspurger, *À propos du lemme fondamental pondéré tordu* (2009),
§4.4, pp. 144–146, uses the inverse image of a Levi under the simply
connected covering of the derived group to index the classes over a
rational orbit. This module derives the group and stabilizer facts
needed for that indexing in `CoverIntegral`.

## From the arrangement to a Levi

The map from the split torus of the arrangement to the connected
centralizer $D$ factors through the Levi $R$. Its map into $R$ may have
a kernel. `splitCentralizer` replaces it by a closed split subtorus
of $R$. The image is central in $R$ because $R$ represents the
centralizer of the original map. Thus the centralizer of the subtorus
contains $R$, and the factorization gives the reverse inclusion.

`coverGroup` applies `leviCoverGeneration` to this subtorus. A common
cocharacter realizes the inverse image Levi as a closed subgroup in
the covering group. For $j:D_{\rm sc}(F)\to D(F)$, this gives normality
of the image, identifies the rational image of the covering Levi with
the preimage of $\operatorname{im} j$ in $R(F)$, and gives generation
of $D(F)$ by $R(F)$ modulo $\operatorname{im} j$.

## Transport to a class chart

`ClassChart.LeviCoordinates` identifies both groups in the class
refinement with the corresponding rational Levi groups, compatibly
with projection and inclusion. It also specifies an injective
equivariant map into the Lie algebra of $R$ lifting the point $Y$ of
the chart. This allows a translation by a fixed central vector.

The group equivalences transport the image and generation results.
Since $Y$ comes from the Levi Lie algebra and has toral centralizer,
`toralCentralizer_le` puts its stabilizer in the Levi. Pulling that
stabilizer back gives exactly the stabilizer in the refinement by
equivariance and injectivity of both the differential of the Levi
inclusion and the given embedding. The existence of coordinates for
a particular class refinement remains a hypothesis.
