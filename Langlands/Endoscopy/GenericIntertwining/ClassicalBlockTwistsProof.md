# Proof that the block cocharacters detect the restricted coroots

`Langlands.Endoscopy.GenericIntertwining.classicalBlockTwists` proves
[`ClassicalBlockTwistsStatement`](ClassicalBlockTwists.md). This lattice
calculation verifies the detection hypothesis of
[`PadicSourceGalleryStatement`](PadicSourceGallery.md) for the p-adic
normalization argument associated with AGIKMS, arXiv:2410.13504v3,
§1.7, Proposition 1.7.2 and Appendix A.6, pp. 151–156
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The archimedean argument and the comparison with matrix valuations
(`ArthurNormalization.ExponentsMatch`) are separate.

## A criterion using the level

`ArthurNormalization.detect_of_level` uses the additive subgroup generated
by a family of cocharacters in the split center. Suppose it contains
\(ma\) for the level \(a\) and some integer \(m\ne 0\). This allows
\(a=0\). Write a restricted coroot as the
restriction of \(\alpha\). If it vanishes on the family, the kernel of
\(y\mapsto\alpha\cdot y\) contains the generated subgroup. It follows that
\(\alpha\cdot a=0\), since the pairing is integral. For a positive coroot
this means membership in the Levi's positive coroots. Every vector in the
split center pairs to zero with that set. For a negative coroot apply the
same argument to its opposite. The restriction also vanishes off the split
center by its definition as a function on the ambient lattice. It must
therefore be the zero weight.

## The signed indicators

For a label \(t\) put
\(f_t(x)=\mathbf 1_{x=-t}-\mathbf 1_{x=t}\). It is odd and vanishes at
zero. Applying \(f_t\) coordinatewise to the level preserves invariance
under the signed Galois permutation. The four forms of positive coroot
give equations of the form
\(a_i-a_j=0\), \(a_i+a_j=0\), \(2a_i=0\), or \(a_i=0\)
when they lie in the Levi. Each of these equations is preserved by \(f_t\).
Thus \(f_t(a)\) lies in the split center whenever the level is Galois fixed.

Choose a row in each block by surjectivity of `coordinateBlock`.
Monotonicity of the labels and `SelfDualBlocks.coordinateBlock_eq_iff`
ensure that its label is the label of every row in its block. Use
\(f_t(a)\) for the block of label \(t\). In all the models, each coordinate
of \(a\) is a row label or its negative. Self-duality supplies the opposite
label by reversing that row. If \(T\) is the finite set of distinct row
labels, then
\[
 2a=\sum_{t\in T}(-t)\,f_t(a).
\]
Indeed, in coordinate \(j\) the two indicator sums pick out \(-a_j\)
and \(a_j\), respectively. This proves the subgroup condition of the
criterion, including when a middle block has label zero.

## The classical models

The split symplectic and odd orthogonal levels have trivial Galois action.
For the unitary level, reversal negates the row label, so negative reversal
fixes the level. In both cases the level uses the negative label. For
special even orthogonal groups `Even.Geometry.level_standard` supplies
Galois invariance, and the formula for the level allows the last coordinate
to take either sign.

For the full group the same calculation takes both the level and the row
labels from `Even.stableFlag s`. This erases the wing when the last cut
equals \(m\) in dimension \(2m+2\).
`ArthurNormalization.stableFlag_splitCenter` applies `EvenWeights.stable_center`
from [the calculation of nilradical weights](EvenNilradicalWeightsProof.md).
Thus the split central lattice for the stable flag equals that of the
full level of the original flag. The `extended` field does not enter the
lattice conditions. When the stable flag erases a wing, `Even.Geometry.wing_same` identifies the two
Levi subgroups in the special orthogonal group. The realization and
exhaustion parts of `Even.geometry` characterize membership in the split
central lattice by existence of a representing cocharacter in that
subgroup. This characterization uses the same frame and depends only on
the subgroup. Equality of the lattices gives equality of the restriction
maps, so the indicators from the stable flag detect exactly the required
nonzero restrictions for the full level.
