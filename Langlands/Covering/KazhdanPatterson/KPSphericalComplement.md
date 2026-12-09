# Complementary factors in the spherical quotient

`kpSphericalComplementDenominator` multiplies the reciprocal local Hecke L-factors at the finite
places of `S` and at all infinite places. For a character that is the `k`th power of the idele norm,
the product is entire and nonzero when `k + Re s > 0`. Its finite factors are of the form
`1 − a_v(s)` with `|a_v(s)| < 1` there. The arguments of the real and complex Gamma factors have
positive real part in the same half-plane.

`exists_kpPartialSphericalFactor_completion_of_eq_full_pow` constructs the holomorphic nonzero
correction by taking the quotient of these reciprocal products at `s` and `s + 1`. In a right
half-plane, the completed L-function times the complementary reciprocal product is the finite
Euler product outside `S`. Applying this at `s` and `s + 1` gives the cross-multiplied identity
between the partial spherical quotient and the completed L-functions. The threshold is independent
of `S` because both the full and the partial Euler products have a common half-plane of convergence.

This comparison uses the local normalizers in Kazhdan and Patterson, *Metaplectic forms*, Proposition
I.2.4 and Proposition II.1.2, with the completed Hecke L-function given by Tate's local factors.
