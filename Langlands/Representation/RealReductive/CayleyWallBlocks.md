# Induction in stages with several wall coefficients

`ParabolicPair.IsWallBlockSum` means that a representation of the zero Levi
splits orthogonally into finitely many blocks, each satisfying
`HasCompactRegularWallLimit` for the same parabolic pair $P$. Each block
can have its own wall data. The definition combines the splitting from
`ScalarExtensionSum` with the hypothesis of the two-term formula in
`CayleyCompactRegularWall`.

On connected full real points, suppose the family contains $n>0$ blocks.
`IsWallBlockSum.exists_fine_limits` gives a compact Cartan and a sum of
$2n$ unitary irreducible fine limits for any representation isometrically
intertwined with the normalized induction at zero. Apply
`normalizedInduction_orthogonalSum` to the block embeddings. The two-term
formula supplies a pair of limits for each induced block and gives a compact
Cartan by choosing any one block. `IsOrthogonalBlockSum.refine_of_equiv`
combines the pairs, and a finite equivalence reindexes their disjoint union.
The Hilbert universe of the resulting limits can be chosen independently.

For a pair $S$ with split part containing that of $P$, assume that the
regular element of $P$ lies in the closed positive chamber of $S$. Take a
unitary coefficient of $S$ and an imaginary parameter vanishing on the
split part of $P$. If induction inside the zero Levi of $P$ has the above
splitting, `hasFineInductionSum_of_wallBlocks` gives a transformed induction
sum of length $2n$. The vanishing makes the outer parameter zero in
`exists_zeroLeviParabolicInductionEquivalence`. Apply the result on pairs,
use unitarity of the original induction and realize the limits as full Levi
inductions by `hasFineInductionSum_of_fineLimits`.
`hasCayleyDecomposition_of_wallBlocks` follows by the equivalence with
existence of a finite fine induction sum.
