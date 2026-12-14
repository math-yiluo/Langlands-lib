# Compactness and infinitesimal quadratic invariance

In `compactSkewSubgroup` put $q(y)=B(y,y)$. As in the sublevel bound in
`CartanTubeGeometry`, compactness of the unit sphere gives $c>0$ with
$q(y)\ge c$ on the sphere. Normalizing each nonzero $y$ gives
$q(y)\ge c\|y\|^2$. The closed sublevels of $q$ are therefore compact.

The elements $x\in A$ with $q(xy)=q(y)$ for every $y$ form a closed set
contained in the sublevel $q(x)\le q(1)$. Each such $x$ is a unit. Indeed,
left multiplication has trivial kernel by positivity, so it is bijective
by finite dimensionality. The embedding of the units into $A$ now gives
compactness of the subgroup of preservers. Intersecting with the closed
group $G$ gives the required compact subgroup.

For $z(t)=\exp(tX)y$ the product rule gives
$$
 \frac{d}{dt}q(z(t))=B(Xz(t),z(t))+B(z(t),Xz(t)).
$$
Invariance on this curve implies the infinitesimal condition at zero.
Conversely, the infinitesimal condition at every vector makes this
derivative zero for all real $t$, so the function is constant. Applying
the exponential characterization of both Lie algebras proves the equivalence.
