# Signed ordinary word traces in rank two

`kpSignedOrdinaryTrace` is the trace on the full ordinary discrete spectrum of the outside word acting after `kpSignedAmbientTest`. The two correlations in that operator use the same test at the finite places. Their relative coefficient is complex.

Suppose the joint spherical projection on the specified cuspidal closure is nonzero and `KPRankTwoFixedLevelTraceClassStatement` holds. Let \(F\) assign a scalar to each smooth compact kernel at infinity. Assume that for each \(R>0\) there is a kernel \(\phi\) satisfying
\[
 R\left(\int |\phi(g)|\,d\nu(g)\right)^2 < |F(\phi)|.
\]
Then `exists_kpSignedOrdinaryTrace` provides two kernels and a relative coefficient with \(F(\phi)+aF(\chi)=0\), and the associated trace satisfies `IsRankTwoOrdinaryTrace` for the specified summand. The theorem leaves the displayed estimate and the fixed-level trace class as hypotheses.

For the proof, `integrated_correlation` expresses the integrated operator for a correlation as the adjoint times the operator for its kernel. The unitary integral bound therefore controls its norm by the squared integral above. Taking \(R=n+1\) and dividing by the nonzero scalar yields normalized correlations whose integrated operators tend to zero in norm. The detection theorem `exists_kpAmbientTest_signed` now supplies the scalar condition and nonzero trace together. The signed sum of the two archimedean squares still commutes with the inside finite translations. Both compressions are linear, so trace class follows by the ideal properties applied separately to each term, using fixed-level trace class for the full discrete compression. Linearity also preserves the spherical image and the formula for the distinguished compression.
