# Smoothness in locally injective matrix coordinates

`kpArchMatrixChart` proves `KPArchMatrixChartStatement`. Give the group
its Borel measurable structure and use Haar measure in
`Langlands.LinearLieGroup.finiteDimensionalUnitHomSmooth` to prove
smoothness of $q$. This gives the forward implication by composition.
Write $r$ for the map into the underlying algebra and $e$ for the chart
at the identity. Set $\phi=r\circ e^{-1}$ near $e(1)$.

Suppose the derivative of $\phi$ at $e(1)$ kills $v$. Choose a smooth
one-parameter subgroup $\gamma$ with velocity $v$ in the chart using
`Langlands.Geometry.Manifold.exists_oneParameterSubgroup_hasDerivAt`.
The chain rule gives derivative zero for $r\circ\gamma$ at zero. At
$t$ use $r(\gamma(u))=r(\gamma(u-t))r(\gamma(t))$ to get the same
derivative. Hence the image curve is constant. Local injectivity makes
$\gamma$ constant near zero, so $v=0$.

Choose a continuous linear left inverse $L$ of the injective derivative.
The derivative of $L\circ\phi$ is the identity at $e(1)$. Composing
its smooth local inverse with $L$ gives a map $\psi$ satisfying
$\psi(r(u))=e(u)$ near the identity. This is the linear projection
argument for immersion coordinates in
`Langlands.Geometry.Manifold.ImmersionLeftInverse`, here in the smooth
real case.

For a continuous $f$ with smooth $q\circ f$, fix $x$ and set
$z(y)=f(x)^{-1}f(y)$. The map $r\circ z$ is smooth. Near $x$,
continuity keeps $z$ in the neighbourhood on which $e\circ z$ equals
$\psi\circ r\circ z$. This proves smoothness of $z$ at $x$ in the
target chart, and left multiplication by $f(x)$ finishes the proof.
