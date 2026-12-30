# Linear norm chambers in two projections

`PrincipalCuts.LinearNormChambersStatement` gives a sufficient criterion
for the chamber comparison in `NormChambers` when both sides have linear
Weyl group. The motivation is the extension of the principal Jacquet
argument of Xu (2017), Appendix A, to unitary groups. Xu treats
symplectic and special orthogonal groups. This internal criterion
concerns geometric matrix coordinates and is derived from the norm
bands in `Langlands.Group.GL.WeightChamber`.

The two coordinates in `WeightMatrices` model the two geometric
projections over a quadratic extension. In `LinearNorm.Displays` the
first matrix is diagonal with entries \(d_a\), and the other is diagonal
with entries \(d_{\operatorname{rev}(a)}^{-1}\). The block weights are
strictly decreasing and negate under reversal. The source and target
weights agree at each coordinate, even if the block shapes are specified
separately. The scale has norm less than one and the extremal bound
\(b\) is nonnegative.

The first conclusion compares membership for fixed Levi points with
the displayed matrices, assuming equal norms in the given order. The
second compares entry of geometric conjugacy classes into the two
chambers at points of the pinned norm tori. Here the norms may agree
up to a permutation depending on the point and the target label.
`LinearNorm.Permutations` requires geometric conjugators into the Levi
for each permutation. Their matrices have only the prescribed column
supports, given by the permutation on the first side and its conjugate
by reversal on the second. No assumption on the sizes of their nonzero
entries is needed.

There must be at least one target label. In the unitary case the Weyl
label set has one element. The criterion presupposes the matrix models,
diagonal identities and permutation representatives. It supplies the
comparison in `PinnedChambers.ofModels`, leaving Galois descent, the
rational models and label uniqueness as separate inputs.
