# Comparison of zeta products from right half-plane factorizations

`zetaHalfPlaneComparison` proves `ZetaHalfPlaneComparisonStatement`. Two direct
zeta integrals have the same exterior factor on a right half-plane. The two
Fourier-dual integrals also share an exterior factor on that half-plane. All
four integrals have meromorphic continuations, with a reflection equation for
each direct and dual pair. One direct continuation is nonzero at an analytic
point. For sufficiently large real parameters the two products of finite local
zeta quotients are proportional by `b/a`, where `a` and `b` are the constants in
the two reflection equations.

The nonzero analytic value gives a nonzero meromorphic germ at every complex
point by the identity principle. Reflection transfers that property to the
first dual continuation. In each branch, a half-plane factorization shows that
the first finite product is nonzero on punctured neighborhoods in the
half-plane, so it too has nonzero meromorphic germs everywhere. Dividing the
first global continuation by its finite product gives a meromorphic exterior
factor. The cross-products of the two factorizations agree on the half-plane.
`eq_on_halfplane_meromorphicEq` continues their equality, so the same exterior
factor works for the second member. `finiteZetaProductComparison` then cancels
the exterior factors and specializes to the regular points on the real ray.

This continuation of the common factors is an analytic form of the comparison
in Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples
p-adiques* (1984), B.1.e, printed pp. 80–81. The source compares two global
functional equations with matching factors outside the finite set. The Lean
result uses factorizations on a half-plane and meromorphic continuations of the
completed integrals as its inputs.
