# The upper unipotent Levi action on rectangular matrices

The module `Shahidi/LeviJacquetIntegral` lets the product
`upperUnipotent r R × upperUnipotent c R` act on `Matrix (Fin r) (Fin c) R` by
`(u₁, u₂) • a = u₁ a u₂⁻¹`, through the upper unipotent subgroups of the two blocks of the
Levi factor.

The instance `leviUnipotent_continuousSMul` proves that this action is jointly continuous,
for a commutative topological ring `R`. The proof composes the continuity of the matrix
coercions, of inversion in the subgroup, and of matrix multiplication.

The module `HarmonicAnalysis/ActionStableIntegralCalculus` uses this continuity in
`hasStableHulls_of_continuousSMul`, to build stable compact open hulls for the Levi
action.
