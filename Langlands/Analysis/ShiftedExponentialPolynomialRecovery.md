# Exact coefficient recovery from shifted samples

`shiftedExponentialPolynomialRecovery` recovers a chosen polynomial
coefficient of a finite exponential-polynomial sum with distinct
imaginary exponents. The samples lie at fixed shifts of a real
base point. The sum of the norms of the recovery weights grows at most
as \((1+|t|)^d\), where \(t\) is the base point and \(d\) bounds the
polynomial degrees.

Finite-sample inversion recovers the shifted polynomials at the
origin, with the phase at the base point included. Translating each
polynomial back and removing its phase recovers the original
coefficient. The binomial formula bounds the coefficients of the
inverse translation. The phases have norm one.

`shiftedExponentialPolynomialRecovery_fiber` groups terms with equal
frequencies before applying the same inversion. It recovers the sum of
the specified coefficients over the fiber of the chosen frequency.
