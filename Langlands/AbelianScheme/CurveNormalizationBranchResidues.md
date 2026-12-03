# The branch contribution to the normalization quotient

Suppose a vector space $B$ has a surjective residue map to the product of
copies of $k$ indexed by a finite nonempty set of branches. Let $S$ be a
subspace with diagonal residues such that $B/S$ is finite-dimensional
over $k$. The differences from one chosen branch induce a surjection
from $B/S$ onto a product with one coordinate for each other branch.
`finrank_quotient_ge_branch_count_sub_one` proves the resulting lower
bound on the dimension of $B/S$. Equality holds precisely when all
vectors with diagonal residues lie in $S$.

For a reduced curve at a $k$-rational closed point whose normalization points
above it are all $k$-rational, take $B$ to be the semilocal normalization
and $S$ to be the image of the curve's local ring. The product of the
branch residue maps then has one copy of $k$ for each branch. This is
the rational-branch case of the residue-product quotient used in the
delta criterion for multicross singularities.
[Stacks Project, Lemma 33.40.5](https://stacks.math.columbia.edu/tag/0C42),
[Stacks Project, Lemma 53.16.1](https://stacks.math.columbia.edu/tag/0C1V)

`surjective_pi_of_distinct_rational_evaluations` supplies the surjectivity of
such a residue map for finitely many distinct rational evaluations of a
commutative $k$-algebra. An evaluation onto $k$ has maximal kernel. Two
rational evaluations with the same kernel agree because their values lift
along the scalar map. The kernels are therefore pairwise comaximal, and
the Chinese remainder theorem yields the surjection.
