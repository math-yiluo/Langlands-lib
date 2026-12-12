# Multipliers and enveloping derivatives of compact densities

`KFiniteMultiplierEnvelopingStatement` extends the left convolution clause of `KFiniteMultiplierStatement` to the action of an enveloping element \(U\) on a compact-finite density. If \(a=h\,dk\), \(b=U*a\), and the linear map \(M\) respects left convolution by elements of \(R(\mathfrak g,K)\), it gives \(M(b)=U*M(a)\).

The extension follows from `KFiniteDensityLeftUnitStatement`. Take a compact density \(e\) satisfying \(e*a=a\). The algebra contains \(U*e\), so the convolution clause applies to \(U*e\) acting on \(a\) and to \(e\) acting on \(a\). Associativity of left convolution with the density \(e\) then gives the identity. In the Lefschetz application, \(U\) is the Casimir element and \(a\) is the Lefschetz density.
