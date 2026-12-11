# Weil weights from a rational polynomial of a similitude

`HasWeilPointPolynomial` says that the underlying algebra element of a similitude is annihilated by a monic separable rational polynomial whose complex roots are Weil numbers of weight one for a given cardinality.

`AlgebraicRepresentation.isWeilNumber_of_hasWeilPointPolynomial_pow` applies this condition to a positive power \(a^d\), with cardinality and multiplier \(q^d\). The polynomial relation passes to the complex algebra and its faithful left regular representation. Separability gives a semisimple operator, and each eigenvalue is a root of the polynomial. The scalar character then gives weight \(w\) for the action of \(a^d\), using `isWeilNumber_of_hasEigenvalue_similitude`.

The scalar extension comparison identifies the eigenvalues of the original action with those of the complex group action. The \(d\)-th power of any such eigenvalue has weight \(w\) for \(q^d\), so `hasWeilEigenvalues_of_pow` gives weight \(w\) for \(q\).
