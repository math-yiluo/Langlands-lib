# Polynomial functions on a complex polynomial nonvanishing locus

`exists_mvPolynomial_of_line_polynomials` considers a function \(f\) on
\(\mathbf C^n\) and a nonempty open set \(U\). Suppose that on every
complex affine line meeting \(U\), the restriction of \(f\) to the
parameters landing in \(U\) agrees with a univariate polynomial of degree
at most a fixed \(d\). Then a multivariate polynomial agrees with \(f\)
on \(U\). On a product neighborhood inside \(U\), coordinate
interpolation (`exists_mvPolynomial_of_coordinate_polynomials`) gives
the polynomial, since the coordinate slices are lines. For any point
of \(U\), the line from the center of that neighborhood to the point
compares two univariate polynomials. They agree for infinitely many
parameters near zero, hence identically, in particular at the parameter
of the point.

`exists_mvPolynomial_of_line_holomorphy_and_growth` takes \(U\) to be the
nonempty locus \(p \ne 0\) of a complex polynomial. It assumes that along
every line meeting \(U\) the restriction of \(f\) is holomorphic on the
parameters landing in \(U\), with a bound \(C\max(1,|z|)^d\) whose
exponent \(d\) is the same for all lines. A line meeting \(p \ne 0\)
misses only the finitely many roots of the restriction of \(p\), a
nonzero polynomial. Filling these punctures and applying the Cauchy
estimates (`exists_polynomial_of_finite_punctures_and_growth`) gives
the univariate polynomials of degree at most \(d\) needed for the first
theorem.
