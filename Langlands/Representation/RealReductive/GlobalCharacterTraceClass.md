# Trace class for global and slice tests

`globalTestWeight` views a smooth compactly supported complex test on a linear
real reductive group as a continuous compactly supported weight. The function
is unchanged, and smoothness for the exponential charts supplies continuity.
This passage is complex-linear.

`isTraceClass_integrated_globalTest` applies to a jointly continuous Hilbert
representation satisfying `HasKTypeMultiplicityBound`. For any left Haar measure,
the integrated operator of each global test is trace class. The compact
subgroup acts isometrically after a bounded change of Hilbert realization.
The multiplicity bound gives a common Hilbert basis with the compact
integration estimate. Compact averaging then gives Hilbert–Schmidt
integrated operators for continuous compactly supported weights. Commutation
of bounded linear equivalences with the Bochner integral and the
Hilbert–Schmidt ideal laws transfer this conclusion to the original action.

`isTraceClass_of_integrated_smooth_hilbertSchmidt` gives the trace-class
conclusion for any jointly continuous representation whose smooth compactly
supported weights act by Hilbert–Schmidt operators. Dixmier–Malliavin
factorization writes a smooth compactly supported weight as a finite sum of
convolutions of smooth compactly supported weights. The
closed linear realization and its exponential charts furnish the hypotheses
of the factorization theorem. Integration carries each convolution to the
composition of two Hilbert–Schmidt operators. The product theorem makes
these compositions trace class, and the trace-class ideal is closed
under finite sums. `isTraceClass_of_integrated_hilbertSchmidt` applies
this result when all continuous compactly supported weights have
Hilbert–Schmidt integrated action.

`isTraceClass_integrated_sliceTest` assumes inner type and uses the linear
real reductive structure `zeroReductive` on \(^{0}G\). Its inclusion into
\(G\) is smooth because both exponential-chart structures test smoothness in
the ambient algebra. A covariant test restricts to a smooth compactly
supported weight on \(^{0}G\). The maximal compact subgroup of \(G\) lies in
\(^{0}G\), so the compact estimate comes from the same multiplicity bound on
the original representation. Compact averaging and convolution
factorization for the chosen left Haar measure on \(^{0}G\) give trace class
for the vectorwise slice integral `integratedOperator`.

The global trace-class conclusion is the one in A. W. Knapp,
*Representation Theory of Semisimple Groups* (1986), Theorem 10.2,
printed page 334. The convolution step uses J. Dixmier and P. Malliavin,
*Factorisations de fonctions et de vecteurs indéfiniment différentiables*
(1978), Théorème 3.1, Theorem 3.1 on page 6 of the English translation.
