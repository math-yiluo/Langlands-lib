# Scalar weight under coefficient extension

Let \(\rho\) be an algebraic representation of a similitude group over a field \(K\). The predicate `AlgebraicRepresentation.HasRationalScalarWeight` says that each scalar similitude \(u\in K^\times\) acts by multiplication by \(u^w\). If \(K\) is infinite, `AlgebraicRepresentation.act_scalarSimilitude_of_rationalAction` gives the same formula for units of any commutative \(K\)-algebra.

The proof applies naturality to the scalar similitude with unit parameter \(T\) over \(K[T,T^{-1}]\). Its action on each pure tensor has Laurent polynomial coefficients. Evaluating at \(K^\times\) identifies each coefficient with the corresponding constant times \(T^w\), since evaluations at units of an infinite field separate Laurent polynomials. Evaluation in the new coefficient algebra gives the scalar action on pure tensors, which extends by linearity.
