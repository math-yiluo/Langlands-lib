# Distribution descent for an open subgroup of the units

`HasRestrictedProductPushforward` expresses existence of a Schwartz–Bruhat
test pushforward after restricting the first factor of a product, with its
measure pulled back to the subset. `restrictProductPushforward` gives this
property for an open subset from the original test pushforward. Apply
`BaseChange.embeddedTestPushforward` with the product inclusion and the
identity on the target. Mapping the source measures by the product inclusion
identifies the pulled back product with the product of the indicated measures.

`exists_subgroupInvariantSliceDistribution` applies the factorization of
`LieSliceVolumeDescent` to the product of a locally compact subgroup $Γ$
of units with a conjugation-stable slice $U$ in a subalgebra $B$. Suppose
the conjugation map has a test pushforward for the product of two-sided
subgroup Haar and restricted slice measure, and conjugation preserves the
ambient and subalgebra measures. For a $Γ$-invariant ambient distribution,
its composition with the test pushforward is left invariant in the first
variable. `Distribution.haarTensorFactorization` therefore exhibits it as
subgroup Haar tensored with a distribution on $U$. For each unit of $B$
mapping into $Γ$, pair conjugation on the slice with right multiplication
by the inverse image unit in the ambient group. This preserves the source
measure and the conjugation map, so the slice distribution is invariant
under `sliceUnitSubgroup B Γ`.
