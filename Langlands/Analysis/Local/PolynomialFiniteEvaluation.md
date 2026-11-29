# Finite sampling bounds for polynomial values over normed extensions

`polynomialFiniteEvaluation` compares polynomial values over a normed field extension with finitely many base-field evaluations. For a degree limit and a coordinate norm bound there is a finite set of base-field sample points and a positive constant. For each polynomial of that degree and each extension point satisfying the norm bound, some sample value controls the extension value up to that constant.

Evaluation into all scalar functions is injective over an infinite field. The space of polynomials of bounded total degree in finitely many variables is finite dimensional, so it admits a linear coordinate system given by point evaluations. Expressing a polynomial in the corresponding basis reduces the estimate to bounding each fixed basis polynomial on the coordinate box. The latter bound is the sum of coefficient norms times monomial bounds, using that the algebra map of normed fields preserves the norm. The sample points and constants come from the base-field polynomials and the coordinate norm bound.

This is the finite-dimensional determinant-polynomial estimate used to descend bounded conjugator representatives from a splitting field. It combines the finite evaluation isomorphism with the usual monomial expansion of a polynomial.

`PolynomialFiniteEvaluationFiniteIndexStatement` states the same formula with an infinite field and a finite index type.
