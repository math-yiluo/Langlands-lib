# Finiteness and discreteness from a product comparison

`KPDiscreteTraceFamilyStatement` treats finitely many characteristic-zero
local fields and positive-rank covers with the stated Hilbert torus laws.
At each place fix an irreducible square-integrable linear representation.
Consider an indexed family of tuples of genuine irreducible admissible
covering representations with unitary central characters. Suppose the sum
over the indices of the products of their traces converges in the `HasSum`
sense to a fixed complex multiple of the product of the linear traces,
whenever the local pairs of tests give central average matching for every
character with open kernel. The theorem permits arbitrary Haar measures.
It concludes that the index type is finite and each local covering
representation is square-integrable modulo the center.

## Proof

`kpDiscreteTraceFamily` first transports the comparison to any other family
of Haar measures on the covering centers. Multiplying each covering test by
the ratio of center measures preserves its central average and introduces a
single nonzero product of scalars on the covering trace side.

Use the center measures of `kpWeightedTraceDiscreteness`. Fix one tuple and
one place. At the remaining places choose small compact open subgroups fixing
nonzero vectors of the chosen representations. Their indicators divided by
the subgroup volumes admit matches. Their traces are nonnegative integers
on the entire family and are positive for the chosen tuple. The lemma
`integral_slice` varies just the test pair at the selected place. The products
of dimensions at the other places give integral multiplicities, so the local
weighted comparison proves square integrability there. This works for each
tuple and place separately.

Finally use the central measures of `kpPrincipalTraceFamily` and compact
open subgroups on which projection is injective, obtained from the local
homeomorphisms. Its finiteness criterion applies by the square integrability
just proved. This deduction uses the product comparison as a hypothesis.
