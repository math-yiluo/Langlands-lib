# Point masses from localized plane-wave pairings

The map `linearEquivalenceTestPullback` composes compact smooth tests with
a continuous real linear equivalence. It uses `smoothChartTestPullback`
with full source and target.

Let \(T\) be a distribution on a finite-dimensional real normed vector
space and \(\chi\) a fixed compact test. Suppose every plane wave
\(X\mapsto e^{i\xi(X)}\) paired against \(T\) after multiplication by
\(\chi\) gives the same value \(c\).
`compactLocalizedDistribution_eq_apply_zero_of_planeWave` proves that
\(T(\chi f)=f(0)c\) for every Schwartz test \(f\).

The proof transports \(T\), \(\chi\), and the Schwartz test into Euclidean
coordinates. The plane-wave hypothesis transports by composition of each
covector with the coordinate equivalence. For compactly supported
Schwartz \(g\), the inverse Fourier formula for the localized pairing
gives \(T(\chi\mathcal F^{-1}g)=c\int g\). The inverse Fourier transform
at zero is \(\int g\). Density extends the resulting equality to all
Schwartz \(g\). Taking \(g=\mathcal F f\) and pulling back yield the claim.
