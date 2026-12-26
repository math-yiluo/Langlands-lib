# Proof of the product over places

`descentProduct` proves `DescentProductStatement`, the orthogonal sum
calculation for Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VI.6.10, printed pp. 723–724, (8), (10) and (11).

Write $R=\sum_i R_i$ and $L=\sum_i L_i$. Orthogonal projection onto $P_i$
sends $R$ into $R_i$ since it fixes $R_i$ and kills $R_j$ for $j\ne i$.
Likewise it sends $L$ into $L_i$. Decompose each vector of $R\cap L$ as the
sum of its projections to obtain the intersection formula. Applying the same
projection argument to $\sum_i(R_i+L_i)$ proves the forward implication of
the spanning criterion. Its converse follows by taking sums.

For $X,Y\subseteq Z$, the dimension test in `GMFamily.dDescent` for the
coefficient with centre $X\cap Y$ reduces by the dimension formula to
$\dim(X+Y)=\dim Z$, hence to $X+Y=Z$. If spanning fails, the combined
coefficient and at least one factor are therefore zero.

In the spanning case `Product.collected` assembles an orthonormal basis of
$R^\perp$ from orthonormal bases of $P_i\cap R_i^\perp$. Orthogonality across
places puts these vectors in $R^\perp$ and preserves orthonormality. To see
completeness, project a vector $x\in R^\perp$ orthogonal to all these basis
vectors onto $P_i$. Its projection lies in $P_i\cap R_i^\perp$, with all
coordinates zero by self-adjointness of projection. Summing gives $x=0$.
The same construction applies to $L$.

The Gram volume of the two bases joined together is independent of the
orthonormal bases chosen in each space, by
`GMFamily.RootRestriction.gramVolume_join_indep` and
`GMFamily.RootRestriction.gramVolume_sum_swap`. Use the assembled bases, then
reindex by place first and by the disjoint union of local labels second.
The Gram matrix is block diagonal since the $P_i$ are pairwise orthogonal.
`Product.gram_sigma` orders the places, applies `Matrix.BlockTriangular.det_fintype`
and identifies each diagonal block by reindexing its fibre. The determinants
are nonnegative since these are Gram matrices, so the square root of their
product gives the product of the local Gram volumes, including empty blocks.
