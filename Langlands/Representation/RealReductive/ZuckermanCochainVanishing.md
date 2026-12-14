# Vanishing from leading terms of the coefficient action

For quotient and coefficient weight bases as in `CochainFrame`, choose directions embedded in both the quotient basis and the polynomial variables. `Raises` describes polynomial multiplication in one of these directions, preserving the coefficient label. Assume the coefficient weight spaces are finite-dimensional.

`CochainFrame.vanish_below` assumes that raising the corresponding exponent adds the direction's weight and that entries of the coefficient action strictly increasing total degree are nonzero exactly for `Raises`. Then relative cohomology vanishes below the number of directions. The weight equation is preserved along Koszul steps. The off-diagonal entry formula identifies the degree-raising differential entries with those steps, so the Koszul bounds and level dimension formula give vanishing.

`CochainFrame.vanish_above` assumes the analogous rule for transposed entries, with the opposite weight shift. It gives vanishing when the cohomology degree plus the number of directions exceeds the quotient dimension. The complement of the exterior subset reverses an insertion, and the evaluation pairing transposes the matrix entry. Thus the same matching argument applies in complementary degree. Above the quotient dimension the cochain space already vanishes.
