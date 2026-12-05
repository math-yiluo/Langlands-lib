# Norm density of smooth vectors for a Lie group

`Langlands.Archimedean.LieGroupSmoothDensityStatement` says that the vectors
with smooth orbit maps are dense in a strongly continuous representation
of a finite-dimensional real Lie group on a complex Banach space.

The proof `Langlands.Archimedean.lieGroupSmoothDensity` extends the
normalized kernel argument of `dense_smoothVectors_units` to arbitrary
Lie groups. Fix a vector \(v\) and choose an identity neighborhood on which
\(\|\pi(g^{-1})v-v\|<\varepsilon/2\).
`Langlands.Analysis.smoothNormalizedInverseKernel` supplies a nonnegative
smooth compactly supported kernel \(\kappa\) in that neighborhood with
inverse integral one. Its average of the orbit is
\(z=\int\kappa(g^{-1})\pi(g)v\,dg\).

Left invariance of Haar measure writes the orbit of \(z\) as convolution
of the continuous orbit of \(v\) with the smooth compactly supported kernel.
`Langlands.Analysis.smoothCompactKernelConvolution` makes this orbit smooth.
Subtracting \(v\) inside the normalized integral and using the support
bound gives \(\|z-v\|\le\varepsilon/2\).
