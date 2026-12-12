# Summing bounded-degree complex polynomials from real evaluations

`mvPolynomial_eq_of_eval_eq_on_open` uses a real coordinate box inside
a nonempty open set. The image of each interval in the complex numbers
is infinite, so polynomial extensionality on a product of infinite sets
applies.

The polynomials of bounded total degree form a finite-dimensional complex
space. Their evaluations restricted to a nonempty open set determine them,
and finitely many of the evaluations interpolate every polynomial in this
space. If a family of evaluations is absolutely summable at each point of
the open set, summing at the interpolation points gives a polynomial of
the original degree bound. Its evaluations are the absolute sums at all
real points. This derives the polynomial-level regrouping needed when
restricting the exponents of a chamber expansion to a face.
