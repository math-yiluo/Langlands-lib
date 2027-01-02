# The central line in the source coordinates of a mixed comparison

The proof of Lemma 7.6.2 of [AGIKMS](https://arxiv.org/abs/2410.13504v3)
uses the principal comparison of Corollary 4.5.3 on the smaller mixed
parameter. This module adapts the [pinned ray calculation](../Classification/LocalAubertPinnedRay.md)
to that source and supplies a continuous family of central translations.
It uses the [realization of the change of keys](MixedCoordinateChange.md)
so the matrix coordinates are prescribed.

For any source cut $s$ with block shape $B$ and a chosen block Levi chart
$R$, `MixedSourceLevis.CutLevi.centralLine` takes a unit $t$ of the matrix
field to the element of the Levi with block scalars

$$
 t^{\ell-1-2j}\qquad(0\le j<\ell,\ \ell=\operatorname{length}(B)).
$$

Blockwise scalar matrices commute with the entire product Levi. Pulling
them back along the chart gives central elements. Multiplicativity follows
from integer powers in the commutative unit group, and continuity from
continuity of those powers, the scalar embedding on each block and the
inverse chart. `centralLine_apply` gives the Levi coordinates.
`centralLine_ambient` computes the matrix of the actual translation after
embedding by the descent chart, using its diagonal compatibility.

For a pinned realization `A`, `A.sourceMap h` writes the GL map in any
equal degree via `h`. `sourceMap_iff` shows that to check a matrix identity
on the ambient group one can use the common rational chart and its given
coordinate function. Eliminate the final equality of degrees and apply
`A.coord` on the chart. Surjectivity gives the converse.

Suppose now that the cut is reflection stable and the scale is fixed by
the field involution with multiplicative valuation less than one.
`A.matrixRay` assumes `PinnedRayStatement` and the matrix powers of this
source map with the displayed weights. It applies `PrincipalCuts.fieldRay`
using the module topology of the p-adic tower. The pinned formula gives
preservation of the opposite radical and positive principal levels, and
fixes the block scalar. Together with strict valuation order, involutivity
and `centralLine_apply` this gives `MixedSourceLevis.CutLevi.MatrixRay`
at the specified scale. The ordinary chambers and measured comparison of
translations still require separate hypotheses.
