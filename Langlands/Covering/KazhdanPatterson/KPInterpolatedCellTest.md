# Matched interpolated regular-cell tests

Fix a field element $\varpi$ of positive order and finitely supported
complex coefficients on strict weights. `kpInterpolatedCellTest` sums the
normalized regular-cell tests on the diagonals $\varpi^w$ with these
coefficients. `kpInterpolatedCoverTest` uses the same coefficients on the
projected covering tests. These constructions implement strict-weight
interpolation inside the Schwartz–Bruhat spaces.

`kpInterpolatedCoverTest_anti` follows from the inverse coefficient character
law on each summand. In odd degree prime to the residue characteristic,
with splitting containing the cell level $I$, `kpInterpolatedCellMatch`
proves orbital matching. The star map is the power lift, and on this lift
projection preserves each summand. Multiplication by the respective Weyl
factors gives the same indicator on both sides for each summand. Summation
and the pointwise matching criterion give the result.

For coefficients satisfying `IsKPCellInterpolation` on a set $S$, its
`linear_trace` and `cover_trace` lemmas compute the character distributions
of admissible representations whose cell exponents belong to $S$. On the
cover the representation must have the given kernel action and the same
odd tame and splitting hypotheses apply. By linearity and the individual
cell expansions the results are `kpCellProjection` times, respectively,
$\mu(I)$ and $|\mu_n(F)|\,\widetilde\mu(\widetilde I)$, where
$\widetilde I$ is the split lift. These factors agree for a pushforward
base measure by `kpMap_liftSubgroup`.
