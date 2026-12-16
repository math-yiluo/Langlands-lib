# The submodule side of real endpoint fusion

Take an irreducible admissible real discrete series block $\delta$ of rank
two, and centered segment quotients $I,J$ of lengths $k+1,k+2$ on that
block. `realDualExteriorReverseFusion` supplies two injective intertwiners.
The first embeds $J$ into the induction of $I$ at $-1/2$ followed by
$\delta$ at $(k+1)/2$. The second embeds that induction into the reversal
of the fine descending induction on $k+2$ copies of $\delta$.

These maps are obtained by Hermitian transposition of `centeredSegmentBottomFusion`
and the bottom map of `realDualExteriorRefinement`. The centered segment
pairs with itself by `segmentQuotientHermitianDual`, since $-(-k/2)-k=-k/2$,
and the same identity works at each length. On the single discrete block
one can also use `realDiscreteSeries_hasSelfPairing` directly.

For the first map, `blockTranspose` uses `exists_inducedHermitianPairing`
on the induced side and the block pairing on the quotient side.
Admissibility of the induction and surjectivity allow the use of
`exists_injective_hermitianTranspose`. For the second map the two sides
are induced, so `inducedHermitianTranspose` applies. The operation on
parameters is negative complex conjugation. Applying it twice restores
the original bottom shifts, and on the descending fine parameters it
agrees with reversal by the identity $i+\operatorname{rev}(i)=k+1$.
Reversal preserves the constant block sizes and coefficients.
