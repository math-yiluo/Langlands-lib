# Geometry of the closed Cartan tubes

The radius `cartanRadius` is \(\sqrt{B(X,X)}\), where \(g=k\exp X\) is the
Cartan decomposition. The second coordinate of the inverse Cartan
homeomorphism gives \(X\) continuously. For \(r\geq 0\), the sublevel
\(\operatorname{cartanRadius}(g)\leq r\) is exactly `R.cartanTube B r`.

The restriction of \(B\) to \(\mathfrak p\) is positive definite. Its
quadratic form has a positive lower bound on the unit sphere whenever
the sphere is nonempty. Scaling bounds each closed quadratic sublevel
by a closed ball, so the sublevel is compact in finite dimension. The
image of its product with \(K\) under the Cartan map is the corresponding
closed tube. Conversely, continuity bounds the radius above on any
compact set.

Left multiplication by \(K\) leaves the \(\mathfrak p\) coordinate
fixed. Right multiplication by \(k\in K\) replaces it by
\(\operatorname{Ad}(k^{-1})X\), which preserves \(B(X,X)\).
The radius also bounds `smoothedCartanRadius` from below and differs
from it by at most \(\varepsilon\) when \(\varepsilon\geq 0\). These
bounds follow by comparing the squares with \(B(X,X)+\varepsilon^2\).
