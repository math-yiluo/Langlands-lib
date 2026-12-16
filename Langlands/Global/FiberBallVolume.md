# Leading volume on a fiber from a measure-preserving level chart

Suppose $Q$ takes values in a finite-dimensional real vector space $V$ and
$F(v,y)$ has level $v$. Fix $i\in V$ and a parametrization $g$ with domain
a finite-dimensional real vector space $E$. An `IsFiberChartLift` is the
condition that a map $T$ on $V\times E$ has the following properties near
zero. Its value at $(u,x)$ has level $i+u$, its value at $(0,x)$ is $g(x)$,
and $F(i+u,y)=T(u,x)$ exactly when $F(i,y)=g(x)$.

Write $B_r$ for an open ball of radius $r$ centered at zero. If $T$ has
invertible strict derivative $D$ at zero, the inverse function theorem
makes $T(B_r)$ open for small positive $r$. `IsFiberChartLift.balls` proves

$$g(B_r)=Q^{-1}(i)\cap T(B_r),\qquad
 F^{-1}(T(B_r))=B(i,r)\times F(i,\cdot)^{-1}(g(B_r)).$$

The first equality also gives `map_nhds`, identifying the image of the
parameter neighborhood filter with the relative neighborhood filter on
the fiber.

Suppose $Q$ and $F(i,\cdot)$ are measurable and $F$ sends $dv\times\nu$ to
$\mu$, where $dv,\mu$ are additive Haar measures and $\nu$ is s-finite.
For $\xi=F(i,\cdot)_*\nu$, the two identities give
$\mu(T(B_r))=dv(B_r)\,\xi(g(B_r))$. The full chart has leading volume
$\mu(D(B_1))$ by `hasBallImageVolume_of_equiv`, which compares it to
its affine tangent via `HasBallImageVolume.transfer`. Dividing by the
level ball mass and applying additive Haar scaling gives the formula of
`IsFiberChartLift.volume`,

$$\lim_{r\downarrow0}\frac{\xi(g(B_r))}{r^{\dim E}}
  =\frac{\mu(D(B_1))}{dv(B_1)}.$$

This local argument derives a fiber coefficient from the full chart and
applies even when the fiber measure is given only as a pushforward.
