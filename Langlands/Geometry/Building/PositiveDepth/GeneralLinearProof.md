# Proof of the positive-depth quotient formulas for `GL_N`

In `Langlands.Geometry.Building.PositiveDepth.GeneralLinearProof`, the theorem
`Langlands.Geometry.Building.generalLinearPositiveDepth` proves
[`GeneralLinearPositiveDepthStatement`](GeneralLinearStatement.md) for all `N` and
all parahoric-building data in the statement.

The proof starts with `maximalSplitTorusConjugacy` to conjugate the given maximal split
torus to the diagonal torus. It uses `ParahoricBuildingData.basedTransport` to transport
the groups and affine roots of the apartment. At depth `r > 0`,
`mem_minimalCongruentBasePoints_splitTorus_iff` identifies the minimal congruent subgroup
of the diagonal torus over `F` with the points whose coordinates lie in `1 + 𝔪^⌈r⌉`.
[BasedTransport](GeneralLinear/BasedTransport.md) · [CentralizerDiagonal](GeneralLinear/CentralizerDiagonal.md)

At each point, the proof writes the transported root values as `y_k - y_l`. The image of
`P_{x,r}` consists of the matrices `g` with
`ord_F((g - 1)_{kl}) ≥ ⌈r - (y_k - y_l)⌉` for all `k, l`. The two inclusions follow from
the descriptions of the root groups and diagonal subgroup, and from Gaussian elimination
within this group of matrices. [DiagonalDepth](GeneralLinear/DiagonalDepth.md)

For `0 < r ≤ s`, the map `g ↦ g - 1` identifies the coset type with the quotient of the
two additive matrix lattices. Counting entry by entry gives an exponent whose diagonal
part is `N (⌈s⌉ - ⌈r⌉)`. The off-diagonal part counts the affine roots with values in
`[r, s)` at `x`, using their indexing by `k ≠ l` and an integer shift.
[DepthLattice](GeneralLinear/DepthLattice.md) · [AffineRootCount](GeneralLinear/AffineRootCount.md)

Taking `s > r` sufficiently close to `r` gives `P_{x,r+} = P_{x,s}`. The diagonal part
contributes `N` to the exponent at positive integral depths and zero at other depths.
The off-diagonal part counts the affine roots of value `r`. At a special point all
differences `y_k - y_l` are integral, giving `q^(N²)` at positive integral depths and
one coset at other positive depths. In a chamber an affine root with integral value
could be shifted to one vanishing at `x`, so the cardinality at positive integral
depths is `q^N`. [QuotientCount](GeneralLinear/QuotientCount.md)
