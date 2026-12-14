# Mixed moments as words of standard tests

`KPTraceCoverData.tameLetters` converts a list of triples $(w,m,k)$ into a
list of tests with an adjoint flag, in the order used by `tameWordTrace`.
Each triple contributes $m$ copies of the first test followed by $|k|$ copies
of the second test. These latter copies carry the flag precisely for $k<0$.
`tameScale` multiplies by $q_w^{-m/2}$ for each triple. This removes the
normalization in `RankTwoTameScalars` without altering the determinant power.

For positive residue cardinalities and a system satisfying `RankTwoTameScalars`,
`tameScale_mul_letters` identifies the scaled product of `heckeLetters` with
`RankTwoMoments.word`. Indeed, the determinant has norm one by Hermitian
symmetry, so its conjugate is its inverse. The proof splits the integral
exponent into the nonnegative and negative cases, then inducts over the list,
cancelling the square roots in the first scalar.

`hasSum_tameWords` applies this computation to a convergent expansion weighted
by $c_i$. Given a set containing the support of $c$, only indices in this set
need compatible pairs. The product times $c_i$ is still supported there, so
`hasSum_subtype_iff_of_support_subset` restricts the expansion. Scaling this
sum and using the product identity termwise gives the mixed moment expansion,
including the empty list.
