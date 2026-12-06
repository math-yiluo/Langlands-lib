# Smoothness of a Harris coefficient with a compactly smoothed vector

Write $p$ for the matrix realization of the Harris norm-one group. Let
$\phi$ be a smooth function of the ambient matrix entries whose restriction
$\phi\circ p$ has compact support. With respect to the supplied Haar measure,
let $v=\int \phi(p(k))P(k)x\,dk$. Then
`harrisNormOneSmoothedCoefficient` proves that
$g\mapsto\langle y,P(g^{-1})v\rangle$ has smooth local extensions in the
real-algebra coordinates of the norm-one group.

Left invariance moves the inverse action to the scalar factor, giving
$\int \langle y,P(k)x\rangle\,\phi(p(gk))\,dk$.
The closed matrix embedding makes the inverse image of a closed
matrix ball compact. As $g$ ranges in the inverse image of the corresponding
open ball, the integrand is supported in the product of the inverse compact
neighborhood with the support of $\phi\circ p$. For each $k$, right
multiplication by $p(k)$ is linear in the matrix entries of $g$. The compact
linear-parameter integral theorem therefore supplies the local smooth
extension in every real-algebra coordinate chart.
