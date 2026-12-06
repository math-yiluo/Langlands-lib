# Conjugation invariance of the regular Harris character

`harrisRegularCharacterConjugacy` proves
`HarrisRegularCharacterConjugacyStatement`. For the central character of an
irreducible algebraic coefficient, a regular trace character of a Harris
real representation takes the same value at conjugate regular semisimple
points. The conjugacy is in the full real point group. The trace condition
uses the prescribed Haar measure on the norm-one section.
[Regular character functions](HarrisRegularPseudoCoefficientModelReduction.md)

Every real conjugator can be rescaled by a positive central scalar to have
multiplier of absolute value one. On the norm-one section, conjugation
\(c_x(g)=x^{-1}gx\) is a homeomorphism preserving Haar measure, by left and
right invariance. `conjugateTest` composes with \(c_x\) and preserves the test function
conditions. Conjugation acts linearly on the real algebra coordinates,
compact support on the section pulls back along its homeomorphism, and
central scalars commute with \(x\).
[Conjugation geometry](HarrisKottwitzConjugationGeometry.md) ·
[Haar measures](HarrisKottwitzCentralizerHaar.md)

For a test function \(f\), changing variables in its vectorwise integral
gives \(P(f\circ c_x)=P(x)P(f)P(x^{-1})\). Bounded operator composition
preserves trace class, and cyclicity identifies the traces because
\(P(x^{-1})P(x)\) is the identity. Applying the trace identity to
\(f\circ c_{x^{-1}}\) shows that the pullback of a regular character by
\(c_x\) represents the same trace distribution. The pullback is continuous
on the regular locus because conjugation preserves the placewise
characteristic polynomials. It has the same inverse central covariance.
Regular character localization now gives the pointwise equality.
[Integrated action](HarrisKottwitzIntegratedAction.md) ·
[Regular character localization](HarrisRegularCharacterLocalization.md)
