# Regular parameters for joint torus tests

`regularParameter` uses the diagonal orders as exponents and singleton Levi blocks. The matrix root conditions identify regularity with strictly decreasing orders in each factor. In one direction every positive entry gives a positive root or half a positive root. In the other direction each root is represented by a positive entry.

For Labesse (1990), Proposition 9, pp. 526–528 the elementary parameters require exact norm equality. Powers of a ground-field uniformizer in the upper diagonal remain such powers after the cyclic action, since evaluation of the coefficient automorphism factors through evaluation at a single component and fixes extended scalars. Multiplication and induction on the ordered product give this property for the norm. It descends to the base through the injective component maps. Equality of diagonal orders is preserved by the torus norm, so uniqueness of the power representative proves that it commutes with the norm.

`exists_regularParameter` then represents every jointly regular pair up to the compact torus levels. `exists_jointlyRegular` supplies a shift for interpolation by extending the contracting diagonal. Its exponents decrease strictly, and its norm is the positive degree power of the ground-field element.
