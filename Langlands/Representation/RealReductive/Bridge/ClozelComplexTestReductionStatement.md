# Reduction to the twisted Euler–Poincaré function and its trace values

`ClozelComplexTestReductionStatement` asserts that for each `n`,
`TwistedEulerPoincareFunctionStatement.{0,0} n` and
`TwistedEulerPoincareValueStatement.{0,0} n` imply
`ClozelComplexTestStatement n`. Both Hilbert spaces are in universe zero.
No unitary orbital existence hypothesis enters the implication.

The reduction combines the two trace inputs with `unitaryEulerPoincareAssociation`
and `twistedIntertwinerScalar`. For signature `(p,n-p)` the intended factor on
the complex test is `ε (-1)^(p(n-p)) / 2^n`, with `ε` the coefficient extension
sign. This uses the stable matching of Clozel (1991), printed p. 118, (3.19),
and pp. 125–126, (4.15). Compare Clozel–Labesse (1999), Appendix A, printed
pp. 120–123, for the Lefschetz trace and regular orbital formulas with trivial
coefficients and the count of unitary classes.
