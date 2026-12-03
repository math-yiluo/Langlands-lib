# The trace Fourier normalization of the global zeta integral

`divisionGlobalZetaFourier` proves `DivisionGlobalZetaFourierStatement`. The
Fourier transform in `DivisionGlobalZetaFunctionalEquationStatement` agrees with
`AdelicTracePoisson.traceFourier`, with the finrank basis and character
`EqualAnalytic.standardCharacter`, at the rational scale `1/n` for reduced
degree `n`. The standard adelic character is continuous, nontrivial, unitary,
and trivial on rational points.

The proof identifies regular trace with `n` times reduced trace. Over a finite
Galois splitting field, an algebra isomorphism preserves the trace of left
multiplication. On the split algebra this trace is `n` times matrix trace, which
is the split value of reduced trace. The equality descends to the number field
by injectivity of the coefficient map. Trace commutes with base change, so the
same equality on the adele algebra follows by evaluating both linear maps on
the scalar extension of the rational basis.

The integral in `traceFourier` is over adelic rows. The measure in `fourier` is
the image of that row measure under the inverse coordinate map. The coordinate
homeomorphism changes variables between the two integrals and the trace
identity identifies their integrands.

A. Weil, *Basic Number Theory*, 2nd ed. (1973), Chapter XI, §1, printed p. 202,
uses reduced trace to identify the additive dual of a central simple algebra.
Chapter XI, §2, printed pp. 203–206 uses the corresponding adelic Fourier
transform in the division-algebra Poisson argument.
