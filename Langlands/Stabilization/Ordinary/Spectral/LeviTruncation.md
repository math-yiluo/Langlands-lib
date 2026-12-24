# Truncation of the spectral comparison

Arthur, *A stable trace formula III*, §4, pp. 48–49 and 53–54, compares
(4.3) and (4.4), then separates the terms in (4.6) using Lemma 4.3.
This module derives the finite comparison used by `LeviEstimate` from
hypotheses on the untruncated expressions.

`LeviTerm` consists of a `LeviFamily` in a fixed real strip with a nonzero
space of imaginary shifts, and a finite collection of Schwartz functions
of height with complex coefficients. Its value is the `atZero` sum of
integrals of reflected height functions against the Fourier transform of
the restricted multiplier. `LeviExpansion ρ r D` requires such a finite
sum of terms at each nonnegative radius for all bounded tests. The
families and coefficients can depend on the radius. Widening the strip
changes only the proof of the bound on each base point.

For a family with an `Envelope` and unordered sum zero over nonnegative
radii, `Envelope.truncate_zero` chooses a finite set containing every
possible active radius up to the cutoff and also the specified radius.
The set works simultaneously for all test support bounds and all tests.
For every finite superset, subtract the retained sum from its partial
sum. Discard vanishing terms in the difference. The remaining radii
exceed the cutoff, so the envelope bounds the norm by the triangle
inequality. The differences tend to the negative of the retained sum,
giving the same bound there.

`LeviExpansion.truncate` applies this argument to the difference of the
discrete family and the Levi family. It combines the finite expansions
at the retained radii by indexing terms with pairs of a radius and a
term at that radius. `eventually_estimate` widens both the envelope and
the expansion to any sufficiently large strip. The summed identity,
the estimate on the difference and the expansions are inputs.
