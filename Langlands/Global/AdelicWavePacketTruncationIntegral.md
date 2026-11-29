# Arthur truncation of compact spectral integrals

`WavePacketTruncationIntegralStatement` uses standard Arthur truncation data for
a connected reductive group over a number field and a locally finite Borel
spectral measure `mu` on `ℝⁿ` (`[IsLocallyFiniteMeasure mu]`). The family is
jointly continuous on `ℝⁿ × G(𝔸)`, is left `G(F)`-invariant at each spectral
parameter, and vanishes outside one compact spectral set. Truncation gives
a jointly measurable family, continuous in the spectral variable at every
fixed adelic point. Its spectral integral agrees pointwise with the
truncation of the original integral.

For each standard unipotent radical, rational invariance descends the
constant-term integrand to the product with the compact unipotent quotient.
Its joint continuity follows from the open quotient map. Local finiteness
makes the restriction of `mu` to the compact spectral set a finite measure,
and the normalized measure of the unipotent quotient is a probability.
Continuity bounds the integrand on the compact product, so it is integrable
for these measures and Fubini interchanges the two integrals. The constant
term vanishes outside the original spectral support. For each adelic
argument, `truncationFiniteness` bounds the active rational cosets by a
finite set independent of the spectral variable. Integration commutes with
both finite sums.

To prove joint measurability, `wavePacketTruncationIntegral` factors each coset summand into a continuous constant term and a measurable cutoff. The cutoff is `cutoffKernel` applied to the constant function \(1\), since the normalized radical quotient has mass \(1\). The countable coset sums and the finite parabolic sum preserve measurability.

This is the interchange of truncation and spectral integration in E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, §8, printed p.328 (volume PDF p.337), `lapid-2011-asymptotic-inner-product-truncated-eisenstein`, SHA-256 `760161175f57a28d2e05de1f5638bc205d33123ae95f67ce4296b4b651fa950b`.
