# Weights of the principal ray on the two coordinate systems

`PrincipalCuts.CutWeightsStatement` concerns the ray in
`TwistedAubert.PinnedRayStatement` and the weights used by
`MatrixChamberStatement` and `SignedNormChambersStatement`. It is an
internal calculation for principal transfer. The relevance of the middle
cut to the labels comes from the specialization in `LocalPrincipalSigns`
of Xu's Appendix A, pp. 946–950, especially the discussion after
Proposition A.4 (`xu-2017-moeglin-parametrization-pdf`, SHA-256
`ae83c6a545a4bceb9c4a75878b5da1822904ee7c2c051c92d40be94bdf749c7b`).

Use the block shape of a reflection-stable set of cuts on $N$ coordinates,
with $N$ the dimension of `k` at rank $n$. If the shape has $h$ blocks,
put $b=\max(h-1,0)$ and take `cutWeight` on the blocks numbered from zero,

$$w_j=h-1-2j.$$

These are the exponents of the GL block scalar before taking its twisted
norm. The statement gives `PairedWeights` with these weights. Thus the
weights decrease strictly, lie between $-b$ and $b$, have a later block
whenever above $-b$ and an earlier block whenever below $b$, and change
sign under coordinate reversal. A middle cut occurs exactly when the
degree is positive and all block weights are nonzero. The positive-degree
clause handles the empty shape.

When `k` is nonlinear, the first $n$ coordinate weights $v_i$ are
nonnegative. For any nonlinear target kind `l` of the same rank,
`pairedProfile` assigns these same $v_i$ on the left, their negatives on
the reversed coordinates and zero at the fixed middle position if present.
`BlockShape.ofLabels` groups consecutive equal weights. This target shape
admits `PairedWeights` with bound $b$ and exactly that coordinate profile,
so the left weights agree even when passing between dimensions $2n$ and
$2n+1$. This constructs the numerical weights. Matching the resulting
matrix blocks with the Levi of a particular group is a separate question.
