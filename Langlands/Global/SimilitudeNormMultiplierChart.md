# The norm-multiplier kernel in local matrix coordinates

Let \(E/F\) be the quadratic extension given by the centre of a central simple
algebra and the fixed field of its second-kind involution. At a finite place
\(v\) of \(\mathbb Q\), `normCentreChart` identifies the centre in the norm
target, \(E\otimes_F(F\otimes_{\mathbb Q}\mathbb Q_v)\), with the product of
\(E_w\) over the places \(w\) above \(v\). It combines tensor reassociation with
the completed tensor decomposition of `PlaceTensor`.

Suppose the algebra has a matrix splitting chart over every \(E_w\).
Naturality carries the relative reduced norm through each centre projection.
On pure tensors the induced algebra map agrees with the place tensor chart.
The reduced norm in that chart is the matrix determinant, by
`reducedNorm_eq_chart_det_fintype`. The injectivity of `normCentreChart`
therefore identifies the norm-one equation with determinant one in every chart.

The kernel of the restricted norm-multiplier map is the simultaneous
multiplier-one and determinant-one subgroup. The module gives this criterion
both for the rational involution and for a Hermitian twist using the same
norm-multiplier target.
