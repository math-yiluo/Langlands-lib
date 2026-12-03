# Scalar dilation of a Fourier density

For a nonzero scalar \(s\) and a distribution \(T\) on a finite-dimensional
local vector space, `dilateDistribution s T` is the pushforward by
multiplication by \(s\). `FourierDilationDensityStatement` says that if
\(\theta(Y)\) represents the Fourier transform of \(T\), then
\(\theta(sY)\) represents the Fourier transform of the pushforward, using
the same Haar measure. `locallyIntegrable_smulArgument` also shows that this
substitution preserves local integrability.

The proof `fourierDilationDensity` uses the substitution \(Y=sX\) in
additive Haar integration. The determinant of scalar multiplication is
\(s^{\dim V}\). The Haar factor for this determinant appears in
`pairingFourierSB_scalarDilation` when transforming the dilated test
\(f(s^{-1}Y)\). The inverse factor from the density integral cancels it,
leaving composition with multiplication by \(s\).

This is the covariance of the unweighted Fourier density used in the
homogeneity argument of Harish-Chandra, *Admissible invariant distributions
on reductive p-adic groups*, AMS, 1999, §7, printed pp. 42 and 47. The
calculation applies to any distribution that has a Fourier density for
the given nondegenerate symmetric pairing.

`map_smul_addHaar` gives the scalar change of additive Haar measure used in
the covariance calculation.
