# Twisted signs and the two odd orthogonal spaces

The sign elements in `RealTorusCentralizerStatement` lead to a concrete
centralizer problem for the twisted datum of
[Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1, pp. 195–196](https://arxiv.org/abs/2410.13504v3).
That appendix uses the realization of the disconnected dual group as the
full orthogonal group. Here we work in the isotropic coordinates of
`EllipticPlanes.cross`. The calculation below is derived by linear algebra
for the product of a torus sign with the last exchange. It concerns the
centralizer of this one element in the special orthogonal group. The
centralizer of the entire parameter in the full orthogonal group plays a
different role in the appendix.

Write \(p,q\) for the numbers of positive and negative ordinary signs of
\(r\), and \(c\) for its last sign. By `twist_apply`, the operator acts
on each ordinary hyperbolic plane by its sign and on the last plane by
\((x,y)\mapsto(cy,cx)\). The equivalence `decompose` retains the ordinary
planes in their two sign classes and sends the last plane to coordinates
\((x+cy)/2,(x-cy)/2\). Its inverse uses the lines spanned by
\((1,c)\) and \((1,-c)\). `diagonal` proves that the action becomes
\((u,v)\mapsto(u,-v)\). The projections are half the sum and half the
difference with the involution. `fixed_iff` and `negated_iff` identify
the two eigenspaces in these coordinates.

`split_cross` partitions the sum over the ordinary planes and uses
\(c^2=1\) on the last plane. The resulting two forms are
\[
 B_{\pm}(u,v)=\sum_{i\text{ of sign }\pm}
 (u_{i,1}v_{i,2}+u_{i,2}v_{i,1}) \mathbin{\pm} 2c u_*v_*.
\]
The eigenspaces are orthogonal and have dimensions \(2p+1,2q+1\), including
when either ordinary index set is empty. Conjugating the operator into
these coordinates and taking the determinant of a product map gives
`twist_det`, since the negative space has odd dimension.

`RealEllipticInvolutionStatement` states the isomorphism
\[
 \{(g_+,g_-)\in O(B_+)\times O(B_-)\mid \det(g_+)\det(g_-)=1\}
 \simeq Z_{SO(\mathrm{cross})}(\mathrm{twist}(r)).
\]
The formula in the statement specifies its action on every vector. The
expected inverse restricts a commuting transformation to each eigenspace.
This file leaves that isomorphism as a proposition. Taking the identity
component and identifying the dual root datum of the connected group
require separate arguments.
