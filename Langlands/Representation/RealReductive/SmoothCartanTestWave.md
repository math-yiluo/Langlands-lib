# The shifted Cartan wave average on smooth tests

The Dixmier–Malliavin theorem factors each smooth compactly supported
test function into a finite sum of convolutions of smooth compactly
supported functions. The proof uses the closed linear realization of
the group and transports each convolution back along its range
equivalence. In \(L^2\), these convolutions are Bochner averages of
left translates.

A bounded operator commuting with left translates and taking smooth
tests to compactly supported \(L^2\) classes therefore takes smooth
tests to smooth tests. Apply it to the second factor of each convolution
and use the smooth kernel in the first factor to obtain a smooth
compactly supported representative.

The shifted Cartan wave average satisfies both hypotheses.
`CasimirForm.cartanTestWaveAverageOnTests` is its linear restriction to
the smooth test functions. Its topological support is in the Cartan
tube of radius \(r+T\) if the input is supported in the radius-\(r\)
tube and the time profile is supported in \([-T,T]\).
Continuity and positivity of Haar measure on open sets transfer the
almost-everywhere bound to the smooth representative.
