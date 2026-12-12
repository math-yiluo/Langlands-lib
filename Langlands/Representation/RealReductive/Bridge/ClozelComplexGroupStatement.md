# The complex matrix group with the unitary twist

`ClozelComplexGroupStatement` asks for a real reductive group structure on
`(Unit → M_n(ℂ))ˣ` with identity realization, compact involution as dagger
and maximal compact `U(n)`. For any signature matrix, `θ(g) = σ(g)⁻¹` must
preserve this compact and admit a complex-linear differential acting by
`-σ` on real tangent vectors, in the coordinates of the two twisted
Euler–Poincaré statements.

This adapts `glComplex` and `piConjTranspose_isPositive` to the product with
one factor. The differential formula comes from inversion at the identity.
The stable compact is the one needed in the Lefschetz construction of
Clozel–Labesse (1999), Appendix A, printed p. 120.
