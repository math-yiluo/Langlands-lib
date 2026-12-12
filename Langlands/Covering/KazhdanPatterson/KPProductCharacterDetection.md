# Detecting finite-length representations by product characters

`ProductDetection.HasCharacterDensitiesOn G S` requires that `S` have full
measure for the chosen Borel Haar measure and that every irreducible
admissible complex representation of `G` have a locally integrable density
for its character distribution for this measure. At each point of `S` the
density must give the local character value in the sense of
`JacquetLanglands.HasCharacterValue`, which quantifies over all Haar measures.

`ProductDetection.exists_product_character` treats a nonempty finite product
of second countable, locally compact, totally disconnected Hausdorff groups.
The groups and representation spaces are in `Type`. Suppose the hypothesis
above holds for a set in each factor. Every nonzero admissible smooth
representation of finite length of the product then has a nonzero local
character value on the product of those sets, within any prescribed product
of identity neighborhoods.

## Derivation

The argument uses the composition factor formula
`Character.exists_irreducible_subquotients_distribution_sum`. Its family is
nonempty because a compact open subgroup fixing a nonzero vector has
nonzero trace on its indicator by `Character.distribution_subgroupIndicator`.
Factor each constituent by `TensorDecomposition.exists_fin_factorization`.
Write $\theta_{ij}$ for the density of factor $i$ of constituent $j$.
In each prescribed neighborhood choose a compact open subgroup $K_i$ fixing
a nonzero vector in every one of the finitely many factor representations
there. This uses van Dantzig's theorem on the intersection of the stabilizers
and the given neighborhood.

Let $d_{ij}>0$ be the dimensions of these fixed spaces. Integration of
$\theta_{ij}$ over $K_i$ gives $\mu_i(K_i)d_{ij}$ by the same trace formula.
Consequently every linear relation in $j$ holding on the intersection of
$K_i$ with the given conull set for the functions $\theta_{ij}$ holds for
$d_{ij}$ as well. Starting with the positive integer
$\sum_j\prod_i d_{ij}$, replace one row of dimensions at a time by the row
of values at a single point $x_i$ of this intersection. Some choice keeps
the sum of products nonzero, since the expression is linear in that row.
The final sum is the desired character value by
`BaseChange.hasTwistedCharacterValue_external` with identity endomorphisms,
transport through the factorization equivalences, and additivity of local
values. This derivation only requires integration on the individual factors.
