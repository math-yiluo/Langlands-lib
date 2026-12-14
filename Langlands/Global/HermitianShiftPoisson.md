# Poisson summation with independent translations and modulations

`IsFrameRowTest` requires continuity, integrability for the normalized additive measure and `IsRowDominated` in the chosen coordinates. The last condition controls the finite support by a common denominator and gives rapid decay at infinity. A Schwartz–Bruhat row test satisfies these conditions.

`hasSum_rowShift` evaluates the Fourier series of the row periodization at the class of $-x$. The coefficients are the Fourier transform on negative rational rows, by `fourierCoeff_quotientPeriodization`. Reindexing by negation makes the character factor the positive pairing with $x$. The formula requires absolute summability of the transform on the rational rows. Transport by the two coordinate bijections of `HermitianFramePoisson` gives `hasSum_frameShift`. With a dominated transform the summability follows from the translated lattice bound, giving ordinary Poisson summation at shift zero.

Modulation by a fixed adelic frequency preserves the test conditions because its character is continuous of norm one. Its Fourier transform is a translate of the original transform. Absolute summability on this translate follows directly from `summable_frameLattice_add`. Evaluating the modulated periodization at the negative shift gives `hasPhasePoisson_frame` after translating the Fourier integral.

For a simple algebra and an invertible symmetric coefficient, `quadraticPhaseSeries_frameHaar` now gives Fourier invariance of the series including its evaluation and integral terms whenever the test and its transform satisfy `IsFrameRowTest`. The normalization, character identities and lattice hypotheses come from `HermitianFramePoisson` and `HermitianFrameFourier`.
