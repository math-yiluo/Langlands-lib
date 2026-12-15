# Central averaging on the canonical linear space

`kpTraceLinearBoundedAction` packages the determinant norm-one action on canonical automorphic $L^2$ as a monoid homomorphism to bounded operators. This uses the isometry property of `kpTraceLinearAction`.

`kpTraceLinearOperator.cut` shows that the integrated action of a continuous compactly supported test remains trace class with cuspidal image after applying `kpTraceCutoffAverage`, provided it has these properties before averaging. The measure on the centre is sigma finite and finite on compact sets.

For a cutoff $a$ and character $\psi$, the central averaging operator integrates the inverse central translations with weight $a(z)\psi(z)$. The inversion map on the centre is multiplicative. Thus `integratedIsometricAction` supplies a bounded operator, and `kpTraceInsert.integral` identifies its composition with the original operator as integration against the cutoff average. The ideal property gives trace class. Each translate of the original image lies in the closed cuspidal subrepresentation, so the integral lies there too.

`kpTraceLinearSlices.cutOperator` combines this with `kpTraceLinearSlices.splitOperator` for a test pulled back to the adelic group scheme with cuspidal slices at one finite place. Continuity and compact support pass through the adelic homeomorphism and the normalized split integral.
