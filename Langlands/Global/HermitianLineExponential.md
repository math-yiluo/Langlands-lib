# Exponential coordinates on the real line group

Write $b$ for the real extension of a rational symmetric coefficient and
$\tau,\eta$ for the real extensions of involutions $\sigma,\rho$.
`IsFrameLineTwist` is the relation $\tau(x)b=b\eta(x)$ for every real
algebra element $x$. It holds with $\rho=\sigma$ at coefficient one and
with the Hermitian twist at any symmetric unit. The latter assertion follows
on pure tensors from the defining conjugation formula and extends by addition.

Suppose $b$ is invertible. The element $x$ is $\eta$-skew exactly when
$bx$ is $\tau$-skew. Hence `skewEquiv` identifies the original skew space
with the new one by left multiplication by $b^{-1}$.

For a nontrivial underlying algebra, `IsFrameLineTwist.lie` identifies the
exponential Lie algebra of the line group with the new skew space. The
exponential of a skew element preserves the line form because the involution
commutes with the exponential and $\exp(-x)\exp(x)=1$. Conversely, a line
isometry satisfies the norm-one equation for $\eta$, so it belongs to the
real slice units. The local logarithm criterion follows from
`isExpLieAlgebra_realSliceUnits` in `SimilitudeRealSliceLie`.

Given an identification $e$ of a normed parameter space with the original
skew space, `lineExp` exponentiates $b^{-1}e(z)$. The strict derivative of the
ambient exponential at zero is the identity. The chain rule yields
`lineExp_variation` with differential `frameBallLine`. The inverse of the
exponential chart at one, composed with the linear coordinate change, gives
`lineExp_nhds`, the neighborhood filter equality at zero and one.
