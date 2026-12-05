# Measure on a hyperplane parametrized along a line

Let \(u,v\) be unit vectors in a finite-dimensional real inner product
space \(E\), with \(\delta=\langle v,u\rangle>0\). The hyperplane \(v^\perp\)
is parametrized by projecting \(u^\perp\) along the lines parallel to \(u\).
In `orthogonalProjectionAlong`, the projection of \(y\in E\) is

\[
P(y)=y-\frac{\langle v,y\rangle}{\delta}u .
\]

`measurePreserving_orthogonalProjectionAlong` gives
\(P_*(\delta^{-1}\operatorname{vol}_{u^\perp})
=\operatorname{vol}_{v^\perp}\), where the projection is restricted to
\(u^\perp\) on the left. Both volumes are Euclidean volumes for the
induced inner products.

The proof computes the pushforward of \(\operatorname{vol}_E\) under
\(y\mapsto(P(y),\langle v,y\rangle)\) in two coordinate systems. In the
unit-line coordinates for \(u\) it is the product of the pushforward
from \(u^\perp\) and Lebesgue measure scaled by \(\delta^{-1}\).
The coordinate on the line is changed by
\(s\mapsto\langle v,w\rangle+\delta s\) at each transverse point \(w\).
In the unit-line coordinates for \(v\) the map is
\((z,r)\mapsto(z+rP(v),r)\). Translation invariance in the first factor
shows that it preserves the product volume. Comparing the two product
measures on rectangles of height one proves the assertion.

For a nonzero normal form \(D(y)=\langle v_0,y\rangle\), take
\(v=v_0/\|v_0\|\). Then \(D(u)=\|v_0\|\delta\), and replacing the source
density \(\delta^{-1}\) by \(D(u)^{-1}\) multiplies the target measure
by \(\|v_0\|^{-1}\). This is the change of measure needed when a
contour integral with simple poles is computed along a unit line and
the residue is integrated over the pole hyperplane. The product
argument uses `measurePreserving_unitLineCoordinates` and
Mathlib's change of measure under scaling on \(\mathbb R\).
