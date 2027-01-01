# Twisted products of rational exponentials

`products` uses two linear identifications of the same product space with the Lie algebra. Let $i$ be the ordinary identification, $j$ the reference identification, $T$ the differential of the automorphism $b$, and $A$ the inverse of $1-T$ on the moving space. In the resulting exponential charts $d,e$, uniqueness of the rational exponential gives, locally,

$$
d(x,0)=e(Ax,0),\qquad b(d(x,0))^{-1}=e(x-Ax,0),\qquad d(0,y)=e(0,y).
$$

Indeed $j(Ax-x,0)=T i(x,0)$, and the reference chart respects inversion near zero. Applying `coordinates` to these identities gives the twisted product chart $q$ and the ordinary product chart $r$ conjugated by the chosen point. This yields the mixed translation estimate for $q$ in the reference chart.

`compatible` applies conjugation equivariance and uniqueness to each axis wherever both coordinates are in the chart. `smallAxes` uses naturality under $b$ to show that small exponentials from the fixed axis are fixed. Continuity at zero and `small` give the norm bounds for their conjugation action on both axes by specializing the product norm bound to pairs with one zero component.
