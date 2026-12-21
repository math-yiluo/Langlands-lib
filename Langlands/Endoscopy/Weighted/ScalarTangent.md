# Transport of geometric Lie vectors under scalar extension

Let $M$ be a group scheme over $F$, let $N$ be one over an extension
$E/F$, and fix a homomorphism $i:M_E\to N$. Let $K/F$ and $L/E$ be
coefficient extensions with an $F$-embedding $j:K\to L$.
`GeometricLie.scalarTangent` sends a tangent vector on $M$ over $K$ to one
on $N$ over $L$. It applies $j$ on the dual numbers, uses the inverse of
the base change equivalence on identity kernels, and postcomposes with $i$.
This is the version of `scalarLie` that allows the coefficients to extend
further than the fields of definition and allows a general homomorphism.

`scalarTangent.target` proves that a commuting square of group morphisms
induces a commuting square on these tangent vectors. Postcomposition commutes
with both coefficient extension and the base change equivalence, so the
identity reduces to the given square on the groups.

For affine structure morphisms, `scalarTangent.adjoint` sends any conjugate
of a vector to a conjugate of its image. The conjugating point is obtained
by applying $j$, changing base and postcomposing with $i$. The equality
uses naturality of the adjoint action at each step. When $i$ is an
isomorphism, `scalarTangent.rational` identifies transport of the image of
a rational vector with the image of `scalarLie`. Indeed, extending a rational
vector through $K$ or through $E$ gives the same vector over $L$, and
extension from $E$ commutes with postcomposition with $i$.
