# Leading volumes for the two shifted frame charts

Let $A=\mathbb R\otimes_{\mathbb Q}B$, where $B$ is a finite dimensional
simple rational algebra with involution. Let $e$ identify the real normed
space $S$ with the skew elements of $A$, and write $V$ for the real trace
coordinates. Equip products with the maximum norm. The common coordinate
change `frameBallCoordinates` is the linear isomorphism

$$ C(v,z,b,x)=(L(v)/2+e(z),b,x) $$

from $V\times(S\times A\times A)$ to $A^3$. Here $L$ is `traceLevelLift`.
For additive Haar measures $dx,dv$, `frameBallFactor_pos` gives positivity of

$$ k=dx^{\otimes 3}(C(B(0,1)))/dv(B_V(0,1)). $$

Suppose the full level chart preserves the given product measures.
Consider a map $g$ on $S\times A\times A$ with middle component one at
zero. Assume it lands locally on the specified level and has the indicated
strict derivative at zero. Then the following are the leading coefficients
of the frame measures of images of small balls, with exponent
$\dim_{\mathbb R}(S\times A\times A)$.

* At level zero, `hasRealFrameBall_null` gives $k$ for derivative
  $(x+P(ez),b+x+Q(ez),ez)$ with $P,Q$ linear.
* At the coefficient level, write $U$ for left multiplication by $u^{-1}$
  for a unit $u$ of $A$ and $T x=-\tau(x)u$, with $\tau$ the real involution.
  For derivative $(U(ez)-U(Tx),Tb+U(ez)+Q(Tx),Tx)$,
  `hasRealFrameBall_unit` gives $|\det(L_u)|k$ where $L_u$ is left
  multiplication by $u$.

`HasRealFrameBall` also records the relative image neighborhood filter
and measurability of the images for sufficiently small positive radii.
The proofs apply `frameMeasure_ball_volume` from `HermitianFrameLift`.
The augmented derivative factors as $C$ followed by the corresponding
map of `HermitianFrameJacobian`, using the skew projection obtained by
inverting `realLevelSkewEquiv`. The determinant identities for those maps
ensure invertibility and give the factors by the linear change of variables
for Haar measure. This computation assumes the local level and derivative
conditions for each parametrization.
