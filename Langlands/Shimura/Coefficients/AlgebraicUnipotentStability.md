# Invariant subspaces for square-zero unipotent curves

Let $X$ be a skew element of the scalar-extended algebra with $X^2=0$.
The point $1+tX$ has multiplier one and inverse $1-tX$. Its polynomial
version at the variable $T$ specializes to the point at any scalar $t$.
The first-order evaluation at $t$ is the product of that point with
$1+\epsilon X$.

The proof uses the polynomial jets and scalar coefficients from
`AlgebraicCurveCoefficients`. It applies the square-zero curve calculation
from `SimilitudeUnipotentCurves` with arbitrary algebra and representation
carrier universes. For a functional vanishing on a stable subspace, a
polynomial action coefficient on a vector of the subspace has all its
iterated derivatives zero at the origin. Translation of the jet expresses
each derivative by acting on the vector with the tangent operator. In
characteristic zero this forces all coefficients to vanish, so the scalar
unipotent points preserve the subspace.
