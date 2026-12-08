# Exponential descent to a unitary torus centralizer

`unitaryCentralizerLieAngleIntegral` integrates a matrix test over the
conjugates of an imaginary diagonal by the centralizer of the reference
torus point. `exists_unitaryCentralizerExponentialDescent` constructs one
smooth compactly supported matrix test that gives the group orbital
integrals on regular angles in a neighborhood of that point. The value
of the matrix test at zero is the specified quotient orbital integral
at the reference point.

The compactness of the nearby cluster conjugators in the outer quotient
gives a compact weight of fiber average one. Average the test against this
weight. At the reference point the Weil formula identifies the value of
the averaged test with the quotient orbital integral. At each regular angle,
the original conjugation pullback has compact support on the group. The
product with the translated compact weight has compact support on the
product of the centralizer and the group. Fubini's theorem and left
invariance give equality with integration of the averaged test on the
centralizer. Inversion preserves its two-sided Haar measure.

Translate the averaged test by the reference torus point and use its
exponential transport. The reference point commutes with the centralizer,
so translation of its angles gives the corresponding translation of the
conjugacy family. This constructs the same matrix test for all nearby
angles in the regular filter.
