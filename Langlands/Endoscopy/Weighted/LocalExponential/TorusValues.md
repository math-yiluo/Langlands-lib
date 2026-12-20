# Evaluating a character lattice

`pointValue` evaluates a torus character on an affine point, with the unit group written additively. `tangentValue` takes the infinitesimal coefficient of its value on a dual number point above the identity. The constant coefficient is one by reduction of the tangent vector, so multiplication of character values adds the infinitesimal coefficients.

For points over the ground field, equivariance after scalar extension follows from `characterValue_galoisRepresentation_rationalBaseChangePoint`. For tangent vectors, `tangentExtension` first extends coefficients and then identifies the tangent kernel under base change. The proof of `tangentValue_galois` transports character evaluation through the dual number coefficient map for the inverse automorphism and compares infinitesimal coefficients. This gives the Galois identities needed by the two inertia estimates.
