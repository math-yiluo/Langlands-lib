# The neutral centralizer and its diagonal torus

For a twisted sign in the disconnected orthogonal model of
[Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1, pp. 195–196](https://arxiv.org/abs/2410.13504v3),
the connected dual group and its torus enter the comparison of elliptic
classes in [Kaletha–Mezo, Lemma 6.10.1](https://arxiv.org/abs/2605.06922v1).
This module derives a reduction for their complex points. The topology
on actions is pointwise convergence in the usual complex topology.

## The odd spaces

For any finite set \(I\) and scalar \(c\), let
\[
 B(x,y)=\sum_{i\in I}(x_{i,1}y_{i,2}+x_{i,2}y_{i,1})+2c x_* y_*,
 \qquad Q(x)=B(x,x).
\]
`bilinear` packages the form of `EllipticInvolution` and `quadratic`
defines \(Q\). Its polar form is \(2B\). The proof of `regular` for
\(c\ne 0\) tests against the two coordinate vectors on each ordinary plane
and the last basis vector. `preserves_iff` identifies linear isometries of
\(B\) with those of \(Q\) using polarization.

`RealEllipticComponentStatement` states that the centralizer in \(SO(Q)\)
of the diagonal actions of \((\mathbb C^\times)^I\) consists of these same
actions. Each coordinate acts on its two axes by reciprocal scalars and
fixes the distinguished line. The statement includes \(I=\varnothing\).
The reason for this criterion is that the ordinary weights and the trivial
weight on the last line are distinct. A commuting isometry preserves each
line, the form forces reciprocal scalars on the ordinary pairs, and the
determinant fixes the remaining scalar. The criterion itself is left as
a proposition.

## Conditional comparisons

Write \(r\) for the signs, \(c=r_{\mathrm{last}}\), and \(Q_+,Q_-\) for
the preceding forms on the positive and negative ordinary indices with
coefficients \(c,-c\). `elements` is the set of actions of the special
orthogonal centralizer of `twist r`. `neutral` is its identity component.
`combine` transports a pair of maps to the original space via `decompose`.
Each of the two restrictions to an axis followed by projection, and the
combination map itself, is continuous by pointwise evaluation and finite
dimensionality. The restrictions recover both factors of any combined map.

Assuming `RealEllipticInvolutionStatement`, `bounds` proves that `elements`
contains the combined proper groups and is contained in the combined full
orthogonal groups. Both inclusions use the prescribed action of the
centralizer isomorphism. Assuming also `ComplexOrthogonalConnectedStatement`
at universe zero, `component_eq` proves
\[
 \mathrm{neutral}(r)=\mathrm{combine}_r(SO(Q_+)\times SO(Q_-)).
\]
Indeed each restriction sends the component into the corresponding
identity component. Conversely, the combined proper groups are a continuous
image of a product of connected sets containing the identity.

`partition` splits the ordinary multipliers into independent families for
the two blocks. `combine_ordinary` identifies the resulting action with
`scale` extended by the last multiplier one. `combine_commute` reduces
commutation to the two factors by evaluating on the two axes in the product.
With the additional hypothesis `RealEllipticComponentStatement`,
`torus_centralizer` therefore identifies the centralizer of the ordinary
torus in `neutral` with its own image. Every diagonal scaling commutes with
this image. Evaluating at the vector with coordinates \((1,1)\) on the
last plane gives `scale_mem_iff`, namely that such a scaling is in `neutral`
exactly when its last multiplier is one.

The comparisons concern complex points. Root data, the action on a pinning,
and an identification with the group of a specific endoscopic datum are
separate issues.
