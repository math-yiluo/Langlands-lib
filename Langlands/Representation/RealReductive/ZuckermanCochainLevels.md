# Weight levels for relative cochains

`CochainFrame` collects quotient and coefficient weight bases, with chosen lifts of the quotient basis. The coefficient index is a pair consisting of natural exponents and a label. `Allowed` requires equality of the coefficient weight and the sum of the weights of the exterior slots. `DualAllowed` uses the complementary slots instead.

For finite quotient basis and finite-dimensional coefficient weight spaces, `level_dimension` counts the cochain dimension by the allowed indices. The coefficient indices of each fixed weight are finite by linear independence inside that weight space. Grouping by the exterior subset gives the sum of coefficient weight multiplicities, which is the cochain dimension by `cochain_weight_formula`. Complementing the slots gives the count for the reversed levels.

`column` constructs an elementary cochain for an allowed index and `row` reads the corresponding coefficient. For distinct exponent vectors, the row functional on the coefficient module kills the column vector. The off-diagonal entry formula therefore applies and gives `entry_ne_zero`.
