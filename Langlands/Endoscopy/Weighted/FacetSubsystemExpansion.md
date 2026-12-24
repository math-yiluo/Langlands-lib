# Geometric Lie coordinates inherited by a subgroup

The construction is derived from `Chart.Subsystem` in `FacetRestriction`.
It separates the linear part of same-torus restriction from the choice
of a pinning on the subgroup. The hypotheses specify a rational closed
connected reductive subgroup with embedding $j$, containing the chart
torus geometrically, and identify the image of its geometric differential
by the vanishing of all coefficients outside the prescribed root set $S$.

Over the separable closure, keep the entire toral part and extend a family
of coefficients on $S$ by zero on the other ambient roots.
`Chart.Subsystem.expandLinear` takes the inverse image of the resulting
ambient Lie vector under the differential of $j$. The image hypothesis
gives existence. Injectivity of the differential of the closed embedding
proves the linear identities and uniqueness. Applying the differential and
reading the coefficients on $S$ proves injectivity of the constructed map.
For surjectivity expand the image of any vector of the subgroup, then
discard the zero entries. `expand` is the resulting linear equivalence and
`map_expand` specifies its composite with the differential.

For any lift of a point of the chart torus, `adjoint_expand` gives the
adjoint action on these coordinates. Apply the injective differential,
use functoriality of the adjoint action, and apply `Chart.adjoint_point_expand`.
Multiplication by the character value preserves the zero entries.

When the ambient chart realizes a transport, the root set $S$ is stable
under each of its root permutations. `root_mem_iff` first detects membership
in $S$ by testing a single root vector against the differential image.
In `index_mem` realize the tame operator by an absolute Galois element
using `WeightImage.exists_realizer`. The differential is defined over the
base field, so the conjugate of a vector in its image stays in its image.
The root multiplier is nonzero since its reduction is a unit. Dividing by
this multiplier gives the required membership for the permuted root.

The induced map on the finite set $S$ is injective and hence bijective.
`transport` uses these permutations, the original character action and
the original shifts and graded units on the surviving roots. `restricts`
checks the defining formulas, and `transport_eq` applies
`Transport.Restricts.unique`. These constructions use no pinning of the
subgroup. They give its geometric Lie coordinates and the restricted table
without asserting the existence of a pinned subgroup chart.
