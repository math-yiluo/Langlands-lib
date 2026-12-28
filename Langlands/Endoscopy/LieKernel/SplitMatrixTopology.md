# The subgroups in the Iwasawa decomposition of GL₂

With the [matrix coordinates](SplitMatrixCoordinates.md), write $T$ for the diagonal
subgroup, $N$ for the image of $u\mapsto n(u)=\left(\begin{smallmatrix}1&u\\0&1\end{smallmatrix}\right)$,
and $K=\mathrm{GL}_2(\mathcal O_F)$. The corresponding subgroups of the rational
points are `tSub`, `nSub` and `kSub`. The first is defined as the stabilizer of
$\operatorname{diag}(0,1)$. By the entry criterion it is the stabilizer of every
regular diagonal matrix.

`mat_eq` compares the rational point matrix with `GeneralLinear.rationalPointsEquiv`
by evaluating entries. This transports the existing topological group isomorphism
to `matHomeo`. The closedness of $T$ and $N$ follows from continuous entry tests,
and the compactness and openness of $K$ follow from the results for integral matrices.

`exists_iwasawa` starts with the upper triangular times integral decomposition
of `GeneralLinear.Iwasawa.exists_upperTriangular_mul`. Both diagonal entries of the
triangular factor are nonzero by its determinant. Dividing its upper right entry
by its top left entry gives the parameter $u$ after the diagonal is factored out
on the left. Thus every rational point has the form $t n(u) k$, as needed for
[quotient integration](SplitMatrixCell.md).
