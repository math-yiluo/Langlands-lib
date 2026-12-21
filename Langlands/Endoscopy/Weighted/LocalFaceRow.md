# Weighted class sums on a face Levi

The face comparison for Halleck-Dubé, *The weighted fundamental lemma
for non-split groups*, arXiv:2611.26750v1, §16.1 and Lemma 16.14,
(16.2.2), requires a local weighted integral on the intermediate Levi.
This module builds that row from the integral direction and the original
rational representatives. The construction and proofs are internal.

For an integral model with generic fibre $G$ and an integral cocharacter,
`cellUnit` pulls back the compact open subgroup of $G(F)$ to the Levi
$L(F)$ by the closed inclusion. In `ToralCell.lie_le`, the cocharacter
fixes the ambient point, so its image is in the full torus centralizer.
Commutativity places the centralizer inside the Levi. Taking Lie algebras
then places the kernel of the adjoint operator in the Levi Lie algebra.
Together with `ToralCell.regular` and `ToralCell.stabilizer_eq`, this
allows `CellRow.toral_measures` to use `CellRow.exists_comparison`.
That construction transports stabilizer measures along the subgroup
isomorphism and takes compatible Levi quotient measures.

`LocalLieFamily.faceRow` uses the points of `LocalFaceCell` and Haar
measure giving the pulled-back compact open subgroup mass one. Its Lie
unit is the inverse image of the ambient lattice. `faceProject` lifts
the heights and projects to the relative Euclidean space for the original
Levi inside $L$. For each refining chart, `faceVertices` subtracts the
projected vertex at the first ambient chart. This common translation
cancels the effect of left multiplication by a stabilizer element, since
its ambient image belongs to the original Levi. Right invariance follows
from integral invariance of each height. Translation invariance of volume
proves `faceRow_weight` at every point of $L(F)$.

`ambientMeasure` takes the stabilizer and quotient measures of the given
family at one class. `exists_faceMeasures` uses the equality of the
ambient representatives to transport each of these data, then applies
`CellRow.toral_measures`. `faceMeasures` chooses a system satisfying those
comparisons, allowing the original family to specify the normalization.
