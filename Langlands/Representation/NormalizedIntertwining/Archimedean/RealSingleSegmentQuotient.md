# Bottom quotient for one real segment

`SingleTranslation.realSingleSegmentQuotient` specializes `realSegmentQuotientProjection` to the two equal halves of size $r>0$ in the paired coordinates of $GL(2r,\mathbb R)$. The real parts of the scalar diagonal entries on the parabolic line $D$ are $b+t+m+1/2$ and $b-t-m-r+1/2$, with $t\ge0$. The Levi projection must give the block diagonal part in these coordinates.

Let $X$ and $H$ be cohomologically induced in the same degree from $D$ and its tensor product with the bottom layer, respectively. Then $H$ realizes the generalized subspace of $X$ tensored with the translation module for the character of the corrected parameter. The conclusion `RealSegmentCentralProjection` supplies both an inclusion and a retraction.

The ordinary exterior subset is the second half and the dual subset is the first half. This gives the minimum height and corrects the halves by $-m$ and $+m$, respectively. The equivalence `bottomPadded` reverses each half and inserts two singleton indices. Subtracting $\rho$ gives the two descending strings starting at $b+t+m$ and $b-t-m$. Both singletons have value $b$ with zero correction. This verifies the four-string and ordering conditions for the projection theorem. Neither cohomological realization is inferred from the diagonal entries alone.
