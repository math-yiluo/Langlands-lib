# Rectangular coordinates of the spherical block-swap integral

For source blocks of sizes \(a,b\), the off-diagonal entries of the
integration unipotent form a \(b\times a\) matrix. The measure
`blockSwapMatrixMeasure` is the product of a fixed additive coordinate
measure on the field. For a sigma-finite coordinate measure,
`measurePreserving_blockSwapRootCoordinates` proves that uncurrying the
matrix and relabelling its entries by the inversion roots preserves
this measure. The proof compares the two product measures on
measurable rectangles.

The local integral is over a nonarchimedean local field with its
Borel measurable space. When the second block has size \(b+1\),
`intertwining_blockSwap_matrix` expresses the integral on
\(\mathrm{GL}_{a+b+1}\) as the integral of
\(X\mapsto \Phi(w_{\mathrm{block}} u'(X)y)\) against the matrix measure.
This follows from the coordinate equality in `BlockInversionCoordinates`
and the measure-preserving change of variables. The rectangular
unipotent and Weyl representative are those of Shahidi,
*Fourier transforms of intertwining operators and Plancherel measures
for GL(n)*, §0, pp. 71–72, equations (0.1)–(0.3).

For an additive Haar coordinate measure and a complex spherical
function whose norm character satisfies the root convergence
condition, `integrable_blockSwap_spherical` transports absolute
convergence from `ComplexSphericalIntertwining`. At \(y=1\), adding
an entrywise integral matrix changes the group argument by right
multiplication by an element of the standard maximal compact.
The entries of that element and its inverse are integral, so right
compact invariance gives `blockSwap_spherical_add_integral`.
