# Local operators on slices of a convolution

For the ordinary side of the comparison in Arthur, *A stable trace formula I*, §6, pp. 88–89, (6.6), it is useful to evaluate a local character while the other coordinates of a test are fixed. Height restrictions (§3, pp. 38–39) lead to parametrizations by translates of subgroups. This module derives a criterion for evaluating such a character using the subspaces from `CompactContractions`.

For a unitary class $\tau$ of $H$, a continuous map $t:Y\to H$, a Borel measure finite on compact sets and $a\in C_c(Y)$, `sliceOperator` acts by
\[
 x\longmapsto \int_Y a(y)\tau(t(y))x\,dy.
\]
The norm is bounded by the integral of $|a|$. When the image is contained in a finite dimensional subspace $E$, `slice_trace` proves trace class and computes the trace as the integral of $a$ against the finite sum of diagonal matrix coefficients in an orthonormal basis of $E$. This follows by factoring the operator through $E$, reversing the factors in the trace and integrating each diagonal separately.

For `slice_image`, take a locally compact group $G$ with Haar measure, a subgroup $K$ and a group $D$ mapping to $K$ and $H$ by $i$ and $j$. Now $Y$ is a group and $dy$ is left invariant. Let $p:Y\to G$ be a closed embedding. Assume for every $d\in D$ there is a common translation $k(d)$ in $Y$ with
\[
 p(k(d)y)=i(d)p(y),\qquad t(k(d)y)=j(d)t(y).
\]
For $a=((f*b)*c)\circ p$ and any vector $x$, the integral belongs to `localImage` for $f,i,\tau\circ j$. Indeed, varying $f$ in its left $K$-orbit span defines a linear map into the local model. Left translation commutes with convolution on the right, and changing variables by $k(d)$ intertwines the two $D$-actions. Evaluation at $f$ therefore lands in the specified subspace. Compact admissibility and finite orbit dimension can be applied separately via `localImage_finite`.
