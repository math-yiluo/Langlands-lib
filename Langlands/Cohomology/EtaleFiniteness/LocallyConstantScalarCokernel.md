# Scalar cokernels of locally constant étale coefficients

Let \(F\) be a sheaf of modules over a commutative ring \(R\) on the
small étale site of \(X\). If its restriction to an étale object is
the constant sheaf with value \(M\), then the restriction of
\(\operatorname{coker}(r\operatorname{id}_F)\) has constant value
\(\operatorname{coker}(r\operatorname{id}_M)\). The comparison
`restrictionScalarCokernelIso` uses preservation of cokernels by
étale restriction and by the constant sheaf functor. The constant
sheaf functor takes scalar multiplication to scalar multiplication
by the adjunction with global sections and linearity of evaluation.
A cokernel of a map of finite modules is finite, so the scalar
cokernel of a finite locally constant sheaf is again finite locally
constant.

The theorem `isScalarCokernel_of_inverseImage` applies to an inverse
image functor bijective on morphisms into finite locally constant
sheaves. If a map \(F\to G\) of such sheaves becomes the cokernel of
multiplication by \(r\), injectivity on maps into \(G\) first implies
that the original map kills the scalar. Its factorization through
the scalar cokernel becomes an isomorphism by preservation of
cokernels. The inverse lifts to a map into that finite locally
constant cokernel, and injectivity into both sheaves verifies the
inverse equations. This gives the cokernel property for the original
map.
