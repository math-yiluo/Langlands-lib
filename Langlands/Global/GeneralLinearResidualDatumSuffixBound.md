# A strict upper bound at the start of a suffix

For a list of cuspidal labels $L$ and complex exponents $s$, `suffixUnitPairs L s k`
consists of the pairs $k\leq j<h$ with $L_j=L_h$ and $s_j-s_h=1$.
`HasDatumPacketEvaluation.strict_suffix_bound` shows that if $k$ has a predecessor
and there is at most one such pair, then $\operatorname{Re}s_k<1/2$.
In particular, `penultimate_bound` applies to the penultimate slot whenever there
are at least three blocks. No ordering hypothesis on $s$ is required.

The argument refines the filtered contour estimate in
`GeneralLinearResidualDatumFilteredWall`. With no pair, `neg_of_no_suffix_wall`
gives strict negativity. Otherwise the finite height differences attached to
`suffixFilter` remove all other equal-label walls in the suffix and have nonzero
multiplier at the evaluation point.

The key step is `IsDominantNumerator.suffix_path_bound`. On the ordered path take
separation $b+2$ and cluster width $1/2$, where $b$ is the block count. At level
$k$ the earlier indices are separated and the suffix is clustered. Thus all
clearing factors stay at least $1/2$ away from zero in modulus. The equal ranks
make the centre sum zero. Every difference $x_i-x_k+1$ is nonnegative and one
exceeds $b+3$, so $x_k\leq 0$. These estimates give `groupedEntry_wallBound`
on this plane.

Induct up to level $b-1$ by `path_step`. Each crossing still has gaps at least
two starting in the earlier indices, by convexity along the step. The removed
walls give zero jumps. The remaining jump satisfies `IsDominantNumerator.suffix_wallBound`
by the separated prefix estimate in `GeneralLinearResidualDatumSuffixResidue`.
The initial pairing identity and `exists_gram_of_wallMultiplier` now give an
evaluation with Gram kernel in `gramWallBound k 1`. The strict inequality follows
from `strict_of_gramWallBound`.
