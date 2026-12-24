# Matrix points of the two-block Levi

Let $k$ be a field with a topology making it a topological ring, and
let $a,b$ be positive. Use the standard two-block Levi in the upper
chamber of $\mathrm{GL}_{a+b}$. The continuous multiplicative equivalence
`binaryLeviBlocks` identifies its subgroup of rational points with the
indexed product of the two matrix blocks. It restricts the ambient
matrix chart by `levi_blockRootSubsetEquiv` and inverts the block
diagonal embedding. `binaryLeviBlocks_embedding` verifies that embedding
the recovered blocks gives the original matrix.

`binaryPoints` starts with rational points of the Levi scheme. It
combines `leviRationalPointHomeomorph` with `binaryLeviBlocks` and
`twoBlockLeviContinuousEquiv` to take values in
$\mathrm{GL}_a(k)\times\mathrm{GL}_b(k)$ in that order.

For cut sets $s,t$, `binary_mem` identifies the parabolic and unipotent
radical indexed by the complement of the joined cuts in the intrinsic
simple roots with the respective products of the matrix subgroups of
the two cut shapes. Specifically, it gives an equivalence of membership
tests at each point under `binaryPoints`. The proof uses `faceLevi_mem`
to test membership in ambient rational subgroups and `binary_complement`
to compute their root subset. The ambient matrix formulas reduce the
claim to `binaryRefinement_mem` on the recovered diagonal blocks.
