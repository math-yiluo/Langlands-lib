# Decomposition of a regular geometric summand

`RegularGeometricTermDecompositionStatement` applies to a rational lift with
`RegularGeometricOrbitalData`. The ambient Haar measure is a right-invariant
product of the real, \(p\)-adic, and prime-to-\(p\) factors. Transport from the
stable class reference yields three centralizer Haar measures at the lift.
The statement gives right invariance of these measures and compatible quotient
measures for all three places. For a split test, the geometric summand equals
its rational quotient volume, taken through `ENNReal.toReal`, times the three
ordinary orbital integrals. The real orbital integral uses `orbitalTest` on
the norm-one slice.

The proof transports Haar by continuous group isomorphisms and uses
`regularGeometricCentralizerNormalization` to identify the resulting product
with the centralizer measure in the geometric data.
`regularGeometricQuotientExistence` supplies the three quotient measures,
and `regularGeometricOrbitalFactorization` computes the term.

`RegularGeometricTermVanishingStatement` adds the regular nonelliptic real
hypotheses and the real test's `HasRegularNonEllipticVanishing` property.
The proof applies `regularRealOrbitalVanishing` to the compatible real
quotient. The two presentations of the real measurable spaces agree because
both are Borel. The zero real orbital integral makes the entire term vanish.

This is the product computation for an individual term of Kottwitz's
geometric sum in *On the λ-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), equation (4.1), p. 660.
