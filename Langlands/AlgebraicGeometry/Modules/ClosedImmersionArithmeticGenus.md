# Arithmetic genus of a closed subscheme

`arithmeticGenus_le_of_isClosedImmersion` compares the dimensions of first
structure-sheaf cohomology for a closed subscheme $Y$ of a proper scheme $X$
of dimension at most one over a field. For the inclusion $i$, the map
$\mathcal O_X\to i_*\mathcal O_Y$ is an epimorphism because it is surjective
on affine opens. Its kernel fits into the short exact sequence of module
sheaves. The kernel has vanishing second cohomology by Grothendieck vanishing,
so the map on first cohomology is surjective. Affine pushforward identifies
$H^1(X,i_*\mathcal O_Y)$ with $H^1(Y,\mathcal O_Y)$, and properness gives the
finite-dimensional source needed for the rank inequality. This applies in
particular to the reduction step in the Picard torsion comparison.
[Stacks Project, Tag 02UZ](https://stacks.math.columbia.edu/tag/02UZ),
[Stacks Project, Tag 0CE6](https://stacks.math.columbia.edu/tag/0CE6)
