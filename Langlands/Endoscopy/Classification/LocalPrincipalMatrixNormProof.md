# The radical action in projected matrix coordinates

`matrixNormRay` proves `MatrixNormRayStatement`.

Extend the ambient matrix embedding along each field embedding and
take the product. Continuity follows coordinate by coordinate. A single
projection gives a topological embedding, hence so does the product.
Restriction to the radical gives the homomorphism in `RadicalMatrices`.
The block zero and identity conditions defining the Levi and radical
persist under a ring homomorphism. Continuity of the Levi twist follows
by evaluating the continuous right action at the identity.

The parabolic chart identifies one adjoint action with
\(u\mapsto X\theta(u)X^{-1}\), where \(X\) is the ambient image of the
Levi element \(x\). This gives the ordinary formula when \(\theta=1\).
Applying it twice when \(\theta^2=1\) gives conjugation by
\(X\theta(X)\). Equivariance of the chart identifies that product with
the image of \(x\tau(x)\). Applying the matrix homomorphisms gives the
required identity in every projection.

For a fixed central element \(z\), the twisted argument at \(z^kx\)
is \((z^2)^kx\tau(x)\), by commutation of \(x\) with \(z^k\). In the
ordinary case the argument is simply \(z^kx\). The proof checks the
projection of the block scalar on each pair of block indices, then
uses multiplicativity and preservation of powers to extract the
prescribed scalar at every depth.
