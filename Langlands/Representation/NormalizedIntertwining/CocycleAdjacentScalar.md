# Evaluation at block scalars of order dividing two

The evaluation formula follows from the covariance of the normalized
induction in `Basic`, the model used for Mœglin and Waldspurger's
intertwining operators in *Le spectre résiduel de GL(n)*, §I.1.
The determinant norms and the Levi modulus are positive characters, so
they equal one on elements whose square is one. Consequently the
complex determinant twists and the positive half modulus also equal one
there.

The proof applies parabolic covariance and the scalar character formula
for the block tensor. In the integrand with the inverse adjacent lift,
the scalar from `weylRepresentative_adjacent` enters on the left. The
proof uses its square-one property to compare this integrand with the
one formed with the unsigned permutation matrix. For the product of
the opposite adjacent lifts, `weylRepresentative_adjacent_square`
gives the block scalars to which the evaluation formula applies.

The coordinate formula for a convergent weak integral expresses its
value in the source tensor. The integrand comparison multiplies the
unsigned integrand by a product of complex units. Homogeneity of the
weak integral gives the unsigned integral after division by this
product.
