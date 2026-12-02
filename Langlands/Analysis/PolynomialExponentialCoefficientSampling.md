# Sampling the zero-exponent polynomial

`PolynomialExponentialCoefficientSamplingStatement` fixes a real normed space,
a finite set of complex-valued real-linear exponents containing zero, a degree
bound, and an open neighborhood of a point \(x\). For any polynomial-exponential
sum with these exponents and degree bound, the value at \(x\) of the polynomial
multiplying the zero exponent is a fixed linear combination of finitely many
values of the sum in the neighborhood. The sampling points and coefficients are
uniform over the coefficient polynomials.

The proof uses a line through \(x\) whose direction separates the exponents.
Restriction converts the coefficient functions to one-variable polynomials and
absorbs each exponential value at \(x\) into the corresponding polynomial.
The exponent zero along the line is exactly the zero exponent of the original
sum. The space of tuples of one-variable coefficient polynomials of bounded
degree is finite dimensional. The bidiagonal system for one-variable
polynomial exponentials gives uniqueness from an open interval. Linear
independence of the exponential monomials then shows that the evaluations
on the interval have trivial common kernel on the coefficient space. Choose
finitely many separating evaluations and take a linear left inverse. Evaluation
at zero on the polynomial of exponent zero composed with this inverse supplies
the sampling weights.

`hasDerivAt_zeroExponentPolynomial` considers a family depending on a real
parameter \(u\) near \(u_0\). The family and its pointwise derivative at \(u_0\)
have expansions with the same exponent set and degree bound. Applying the same
sampling formula to both expansions, the proof differentiates the finite
weighted sum and uses the formula on a neighborhood of \(u_0\). It identifies
the derivative of the zero-exponent polynomial evaluated at \(x\) with the
value at \(x\) of the derivative expansion's zero-exponent polynomial.

When the zero-exponent polynomials are constant in the truncation parameter,
the derivative identity applies to the constant coefficient used to define
regularized periods. Zydor uses this coefficient in Theorem 4.1(1)–(3).
[M. Zydor, *Periods of automorphic forms over reductive subgroups*, arXiv v2, pp. 32–33](https://arxiv.org/pdf/1903.01697v2#page=32)
