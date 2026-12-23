# From support spaces to the filtration of a stable Aubert term

This is an internal reduction for the component trace comparison in the
setting of AGIKMS, Appendix B. Let $H$ be the index-two subgroup, $A$ the
full representation and $s$ a stable set of removed roots. Write $P=P_s$ and
$U=U_s$. `Support.source` is the restriction of $A$ to $P$ through $H$.
`Support.coeff` is the coefficient in the actual smooth induced realization
of the Aubert term. The modulus factors of normalized Jacquet and normalized
induction cancel by `inducingRepresentation_jacquet_eq`, using unimodularity
of $U$. Thus `Support.projection` is the quotient map $A\to A_U$ with the
correct $P$-action. Its surjectivity implies smoothness of the coefficient.

`Support.filtration` takes the images of the steps of a $P$-invariant
filtration of $A$ under this quotient map. If the outside operator preserves
the steps, `Support.preserves` proves the same for `valueMap` on their
images. Assume that compact sets of $U$ lie in compact subgroups. For a
`Support.Pair`, the upper step is a sum of two invariant spaces interchanged
by the operator and the lower step is their intersection. The image of the
sum is the sum of the images. `jacquet_map_inf` gives the analogous identity
for the intersection. `Exchanged.of_step` therefore gives the required
projection on the coefficient grade.

Assume $H$ is Hausdorff and $P$ closed. `Support.Models` supplies the
filtration and pairs just described, and `Support.Fixed` identifications
of the induced coefficient grades at the remaining indices. These
identifications must respect the action on values and precomposition by the
inverse group automorphism. By `termTransport_eval` this is precisely the
unsigned operator needed by `InducedGrades.orbitFiltration`. Compact open
cofinality follows from the locally compact nonarchimedean hypotheses.
Applying the result at all stable terms, `filteredTerms_of_support` obtains
`FilteredTerms` when the fixed labels are the folded minimal representatives
with the indicated simple intersections. The construction of such support
spaces and fixed identifications remains a hypothesis. Orientation enters
separately in the Euler sum.
