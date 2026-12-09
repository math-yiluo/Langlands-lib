# Holomorphic germs on complex affine space

Polynomial coordinates give a homeomorphism from `Fin n → ℂ` to the complex
points of the spectrum of `MvPolynomial (Fin n) ℂ`. In these coordinates the
value of a global section is evaluation of its polynomial.

A Zariski open containing a point contains a principal open containing that
point. Restricting a regular section to this principal open expresses it as
a fraction with denominator a power of the polynomial defining the open.
The denominator evaluates to a nonzero complex number at every point of the
principal open. This shows that the values of regular sections are analytic
in the affine coordinates near each point of their domains.

The equivalence `isComplexAnalyticAt_complexAffineSpace_iff` composes those
analytic regular values with the analytic function in the definition of
`IsComplexAnalyticAt`. Conversely, the global variable sections give the
coordinates of each complex point, so they supply the regular functions in
that definition.
