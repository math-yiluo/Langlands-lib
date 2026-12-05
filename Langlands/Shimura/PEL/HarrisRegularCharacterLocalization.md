# Localization of the regular Harris character

`HarrisRegularCharacterLocalizationStatement` says that two regular character
functions for the same representation of the Harris real point group, Haar
measure on the norm-one section, and central character of an irreducible
algebraic coefficient agree on the regular semisimple locus. The character
integral equals the operator trace in
`RealRepresentation.IsRegularCharacterFunction`.
[Regular character functions](HarrisRegularPseudoCoefficientModelReduction.md)

The regular semisimple locus is open because each real place contributes the
open locus of complex matrices with simple characteristic roots. There are
finitely many real places, and the placewise matrix coordinates are continuous.
[Regular matrix locus](../../BaseChange/RegularOrbitParameters.md)

The matrix coordinates of the norm-one section form a closed embedding. For a
matrix tuple \(X\) in the image, the real multiplier \(\nu\) is the real part of
a diagonal entry of \(XJ(X)\) at the distinguished place, where \(J\) is the
archimedean involution. Since \(\nu^2=1\), the inverse matrix tuple is \(\nu J(X)\)
and the inverse multiplier is \(\nu\). These continuous formulas recover the
coordinates of the real point in the closed embedding by an ambient unit and
its inverse. An ambient smooth bump in a closed ball therefore pulls back to
a compactly supported smooth bump on the norm-one section. Such a ball can
be chosen with preimage inside any given neighborhood of the section point.
[Real matrix realization](HarrisKottwitzMatrixRealization.md)

For localization at a regular point \(\gamma\), write \(\gamma=zx\) with \(z\)
a positive real scalar point and \(x\) on the norm-one section. If the character
values differ at \(\gamma\), take the real part of the difference multiplied by
the conjugate of its value at \(\gamma\). After translation by \(z\), this gives
a real function positive in a neighborhood of \(x\). The inverse central
covariance expresses it on the section as a fixed real-linear functional
of the unshifted difference. A nonnegative bump supported in that neighborhood
and equal to one at \(x\) gives a nonnegative integrand with strictly positive
Haar integral. The bump extends to a test function with the prescribed
coefficient central character. Uniqueness of the operator trace makes the
integral of the tested character difference vanish, giving a contradiction.
[Smooth extension](HarrisKottwitzSmoothExtension.md) ·
[Trace uniqueness](HarrisKottwitzTemperedTrace.md)
