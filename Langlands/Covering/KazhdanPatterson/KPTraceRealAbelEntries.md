# The real Abel transform in upper entry coordinates

Let $D$ be a lift of the positive triangular group. For a diagonal parameter $t$,
`D.entry t z` lifts the matrix with diagonal $\exp t$ and strict upper entries
$z$. It is a closed embedding in $z$ when the covering group is Hausdorff.
Indeed the strict upper entries of the projected matrix provide a continuous
left inverse.

Choose `realUnipotentVolume` by transporting product Lebesgue measure along
the upper entry coordinates of the unipotent group. In the product of the
diagonal and a unipotent element, each strict upper entry in row $i$ is
multiplied by $\exp(t_i)$. The determinant of this positive diagonal linear
map is `rowWeight t`. Thus `abel_eq_integral_entry` identifies the weighted
Abel transform with the integral of the function on `D.entry t z` against
ordinary Lebesgue measure in $z$.

For a second lift $E$, `abel_double` compares the resulting transforms of
continuous compactly supported $F,J$ at $t,2t$. It assumes a normalized spin
lift $s$ of the polar factor on the second slice. For singular frames of the
projected matrices with respective singular values $u,u^2$ and $u^2$ strictly
increasing, the hypothesis is

$$
\operatorname{realSpinTrace}(s(z))\, F(D.\mathrm{entry}(t,y))
=\sqrt{\operatorname{triangularWeight}(2,u^2)}\,J(E.\mathrm{entry}(2t,z)).
$$

The closed embeddings preserve compact support under pullback. The comparison
then follows from `integral_spinTriangular` since doubling $t$ squares each
diagonal entry. This combines the triangular comparison and Abel transform
normalizations within the real matching calculation.
