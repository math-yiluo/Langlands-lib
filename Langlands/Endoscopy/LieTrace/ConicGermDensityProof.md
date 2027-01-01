# Local Fourier density for a reductive Lie algebra

`conicGermDensity` proves `ConicGermDensityStatement` by applying
`conicGermReduction` to `conicHowe`, `conicDescent` and `coneExtension`.
The reduction proceeds by strong induction on the dimension of the Lie
algebra. In dimension zero it represents the distribution directly on the
one-point space.

In positive dimension, powers of a contracting square bring compact sets
inside the domains of the local symmetries. On the Fourier side a common
lattice level gives a common compact bound on the supports of the
transformed tests. The reduction applies `conicHowe` to the sequence of
dilated distributions composed with the Fourier transform. Its bounds
yield a finite-dimensional space of globally covariant distributions
with Fourier support in the triple cone. One member agrees near zero with
a dilate of the original distribution. See `ConicGermReductionProof` for
the quotient by the eventual kernel and the passage from agreement on a
lattice level to agreement near zero.

For each member of this space, `conicDescent` uses the induction
hypothesis in strictly smaller dimension. If the centre is nonzero, this
gives a density at zero. If the centre is zero, it gives local densities
off the cone. In the latter case the reduction uses `coneExtension` twice.
Its vanishing clause on the Fourier side rules out dilation eigenvalues
outside the bound in the extension theorem. Its density clause then
propagates local densities across the cone along each chain of generalized
eigenvectors of square dilation.

Undoing the matching dilation yields a globally integrable function
representing the original distribution with respect to the given additive
Haar measure on all tests supported in a single open neighborhood of zero.
