# Restricted tests in the Harish-Chandra Schwartz space

`RealReductiveGroup.schwartzSpace_restrict_testFunction` places the
restriction of a split-character test to `⁰G` in the Schwartz space
for any Iwasawa coordinates. The restriction is smooth by
`contMDiff_restrict` and has compact support by the definition of
`TestFunction`.

A curve derivative along either invariant multiplication curve stays
smooth and vanishes off the original closed support. The local
vanishing follows by continuity of the curve through its starting
point. Iteration gives smooth, compactly supported mixed invariant
derivatives. The weight \(\Xi^{-1}(1+\sigma)^r\) is continuous because
the spherical function is positive and continuous and the length is
continuous. Its product with the norm of each derivative is bounded
on the compact support. These bounds give the defining seminorm
estimates.

This is the compact-test part of the S13.4 route. The ambient
Schwartz space is the one used for orbital separation in Arthur,
*Harmonic analysis of invariant distributions* (1978), Theorem 2 and
Corollary (a), p. 388.
