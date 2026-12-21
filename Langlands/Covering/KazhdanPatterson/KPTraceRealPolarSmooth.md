# Smooth real polar factors

The derivative of the squaring map at a matrix $P$ is the linear map
`polarSquareDerivative P` taking $X$ to $PX+XP$. For positive definite
$P$, the singular frames coincide because its orthogonal polar factor is
one. In that common orthogonal frame the derivative acts on each entry
by the sum of two positive singular values. This proves injectivity,
which gives bijectivity in finite dimension.

At an invertible real matrix $H$, the positive polar factor $P$ is
positive definite and $P^2 = H^\mathsf{T} H$. The smooth inverse function
theorem for squaring at $P$ gives a local inverse near $P^2$. By
continuity, the positive polar factor is given near $H$ by applying this
inverse to the Gram matrix. This proves `contDiffAt_realPolarPositive`.
Smooth inversion on the units then gives `contDiffAt_realPolar` for the
orthogonal factor. These results allow smoothness of rotation entries to
be tested on families of real invertible matrices.
