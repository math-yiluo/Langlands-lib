# Realizing a product in a given rational Levi chart

`LeviChart.ProductSpace` records one simultaneous realization of the two
data in the construction of Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue I*, I.3.3–4, pp. 60–63. It retains the pinned
quasi-split groups, the standard Levi inclusion, the two matrix norms
with compatible conjugators and torus maps, and the embedding of induced
spaces with its matching comparison.

`ProductSpaceStatement` takes an arbitrary rational Levi chart in an
algebraic matrix model whose dual has no normal unipotent subgroup, with
finite Weil descent, dense Weil image and finite geometric outer order.
For a product at a central translate it gives `SpaceProduct`, including
the extension for every smaller norm of the chosen models, and a
`ProductSpace` obtained by choosing such a norm. In each realization
relevance of the smaller datum is equivalent to existence of a common
strongly regular pair and implies relevance of the larger datum.

This combines the rational product family and the compatibility of
matrix norms with `SpaceRelevance`. It allows the Levi chart in the
reverse construction to be supplied independently of the choice of a
representative of the triplet class.
