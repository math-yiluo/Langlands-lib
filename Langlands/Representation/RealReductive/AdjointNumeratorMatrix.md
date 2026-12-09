# Polynomial numerator of the adjoint matrix

`polynomialFunctionEval` specializes polynomial functions on the ambient algebra at a point. `adjointNumeratorMatrix` gives the matrix of the adjoint action in the chosen real Lie algebra basis after clearing its denominator. The numerator uses the adjugate of left multiplication applied to the unit element and then projects the resulting conjugate into the Lie algebra. At a group element \(g\), this specializes to \(\det(L_g)\operatorname{Ad}(g)\), where \(L_g\) is left multiplication by \(g\) on the ambient algebra.

This construction is derived from the adjoint determinant in Wallach, *Real Reductive Groups I* (1988), §2.4.4, printed p. 63. It uses the inverse numerator from `WeylDiscriminantPolynomial` to make the individual matrix entries available as polynomial functions.
