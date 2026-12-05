# The block Levi and its rational characters

`leviScheme` is the block Levi scheme of \(\mathrm{GL}_N\) over \(F\).
The block decomposition supplies its connected reductive structure, and
`leviPointEquiv` identifies its rational points, with the point topology,
with the subgroup of invertible block diagonal matrices.

The determinant of each diagonal block evaluates the corresponding
rational character. `leviNorms` transports the norms of the rational
characters along the point identification.
`mem_commonNormKernel_leviNorms` characterizes their common kernel by
the norm-one conditions on all block determinants, using the determinant
basis of the rational character group of the block Levi. These identities
allow parameters and regular functions to be transported through the
block determinant map. See [the parameter pullback](UnnormalizedParameters.md).
