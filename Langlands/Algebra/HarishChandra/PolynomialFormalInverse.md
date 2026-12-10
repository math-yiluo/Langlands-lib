# Formal inversion of polynomial coordinates

`existsUnique_eval₂_powerSeries_eq` solves a polynomial system for a
formal arc through the origin when its linear part is invertible. It
works over a commutative ring and with finitely many coordinates.

At positive degree \(n\), changing an input coefficient in degree
\(n\) changes the output coefficient by the linear part of the system,
provided the inputs have zero constant terms. The coefficient formula
for products proves this statement by polynomial induction. Starting
with the zero arc, each correction applies the inverse linear map to
the residual in the next degree. Lower coefficients remain fixed.
The stable coefficients define a solution, and the same coefficient
formula proves uniqueness by induction.

This formal inverse calculation applies to polynomial conjugation
coordinates near a Cartan subalgebra, where the linear part in a root
direction is multiplication by a root value.
