# The constant coefficient of a nilpotent germ expansion along a dilation

`nilpotentGermDilationPolynomial` forms the polynomial whose monomial
for each nilpotent orbital distribution has its dilation degree as the
exponent and its value on the test times its germ coefficient as the
coefficient.

`exists_nilpotentGermDilationPolynomial` applies the finite-test nilpotent
germ expansion to a sequence of invariant distributions supported in the
orbit closures of a contracting square dilation of one point. The sequence
is assumed to transform by inverse dilation of test functions. Each
nilpotent orbital distribution is assumed homogeneous in the inverse
modulus, with a nonnegative integral degree. At degree zero it is assumed
to be a multiple of evaluation at zero.

The characteristic coefficients of the dilated points tend to zero.
Consequently, a common tail lies in the finitely many neighborhoods
required to expand the dilations of the dual tests. Duality gives a scalar
recurrence for each dual-test value. Iterating the recurrence and expanding
an arbitrary test on a possibly shorter tail gives a polynomial in the
powers of the inverse modulus. Evaluating its constant coefficient uses
only the degree-zero distributions, so it equals the value at zero
multiplied by a scalar independent of the test.

`germDilationPolynomial_eq_of_eventually_eval_eq` proves uniqueness when
the modulus is positive and less than one. The tail of its inverse powers
is infinite, and two polynomials with equal values at these powers are
equal. This allows comparison of constant coefficients even when the
polynomials arise from different germ expansions.

The construction formalizes the extraction of the homogeneous part of
degree zero from a Shalika germ expansion, as in Clozel, *The fundamental
lemma for stable base change*, Duke Math. J. 61 (1990), §7, around
equations (7.4) and (7.5). It uses
`NilpotentGermExpansionStatement` for the finite expansion and treats
homogeneity and the description of degree-zero distributions as
hypotheses.
