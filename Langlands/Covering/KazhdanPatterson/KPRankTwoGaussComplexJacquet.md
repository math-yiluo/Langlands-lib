# Open-cell Jacquet integrals with a continuous phase

`KPComplexOpenCell.exists_phaseJacquetIntegral_ne_zero` constructs a smooth flat
complex principal-series family with an entire Jacquet integral that is nonzero
at a prescribed parameter. It works for a continuous phase on the complex root
coordinates whose value at the origin is nonzero, and for any additive Haar
measure on those coordinates. In rank two this applies to the complex local
additive phase in the Gauss sum comparison of Kazhdan and Patterson,
*Metaplectic forms*, §II.3, p. 134.

The construction extends the analysis of `KPComplexOpenCellJacquet`. Along
\(w_0^{-1}n(x)\), the new weight is the old weight multiplied by the ratio of
the chosen phase to the standard phase. The denominator is circle-valued, so
the new weight remains jointly continuous and entire in the inducing
parameters. On each compact parameter ball the integrand is bounded by a
constant times the compactly supported bump. This gives integrability and
entireness by `Langlands.Analysis.dominatedHolomorphicIntegral`.

The cutoffs make the weight at the origin nonzero. At the prescribed parameter
the support of the bump lies where the weight differs from its value at the
origin by less than half the norm of that value. After multiplying by the
conjugate of the value at the origin, the real part of the integral is bounded
below by a positive constant times the integral of the bump.
