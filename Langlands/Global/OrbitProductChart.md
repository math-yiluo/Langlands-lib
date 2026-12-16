# Product neighborhoods in orbit coordinates

Let $p:H\to X$ be a projection on a topological group, $f:E\to H$ a
continuous-at-zero section family, and $k:F\to H$ a family with $k(0)=1$.
Suppose that the two projected filters satisfy the
inclusion
$p_*\mathcal N(f(0))\le (p\circ f)_*\mathcal N(0)$.
Suppose also that $k_*\mathcal N(0)$ is the relative neighborhood filter at
one in a set $S$ containing $gh^{-1}$ whenever $p(g)=p(h)$.

`map_nhds_orbitProduct` proves that $(x,y)\mapsto k(x)f(y)$ maps the
neighborhood filter at zero onto the neighborhood filter of $f(0)$.
Indeed, given neighborhoods $U,V$ of zero in the factors, $k(U)$ contains
$W\cap S$ for some neighborhood $W$ of one. For $g$ close to $f(0)$ and $y$
sufficiently small in $V$, continuity gives $gf(y)^{-1}\in W$. The projection
hypothesis permits such a $y$ with $p(f(y))=p(g)$, so $gf(y)^{-1}\in k(U)$.

For a homomorphism $j:K\to H$, assume $p$ is invariant under left
multiplication by the values of both $j$ and $k$. If $p\circ f$ is injective
on $V$, `isOrbitRectangle_product` exhibits the product image as a rectangle
with sides $j^{-1}(k(U))$ and $p(f(V))$. Injectivity identifies the section
parameter and right cancellation then determines membership in the first
side. `isOrbitRectangle_ball` uses the product maximum norm. Finally,
`IsOpenBallChart.measures` gives measurable images of positive finite mass
for small balls by openness and local finiteness, for measures positive on
nonempty open sets.

`HasOrbitBallChart` records an open ball chart whose small balls give such
rectangles with stabilizer side $j^{-1}(k(B_r))$ and measurable orbit side
$o(B_r)$, where the latter has a specified leading volume for the given
measure. `hasOrbitBallChart_of_product` combines the rectangle criterion with
the leading volume and measurability hypotheses for $o=p\circ f$.
