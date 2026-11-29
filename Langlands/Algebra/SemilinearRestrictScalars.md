# Restricting scalars for a semilinear map

Let \(g\colon A\to B\) be a homomorphism of algebras over a commutative
semiring \(R\). Let \(M\) be an \(A\)-module and \(N\) a \(B\)-module, each
with an \(R\)-action compatible with its algebra action. The map
`Langlands.Algebra.restrictScalarsAlongAlgHom` takes a \(g\)-semilinear
map \(M\to N\) and gives the same function as an \(R\)-linear map.

Give \(N\) the action of \(A\) through \(g\). This forms a scalar tower
with \(R\) because \(g\) commutes with the algebra maps. The semilinear
identity is now the \(A\)-linear identity, so `LinearMap.restrictScalars`
gives the desired map. This is the scalar restriction used for the
maps on relative forms over an affine base.
