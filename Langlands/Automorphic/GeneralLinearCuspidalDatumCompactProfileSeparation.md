# Separation by height profiles and compact angular tests

`GeneralLinearCuspidalDatumCompactProfileSeparationStatement` concerns a
continuous complex-valued function on a Euclidean height space times the
standard compact subgroup of \(\mathrm{GL}_n(\mathbb A_F)\). The height
measure is locally finite and the compact measure is finite. Both measures
assign positive mass to every nonempty open set. Given an injective linear
map from height space to the space of block heights, the function vanishes
if all its iterated pairings against projected smooth compactly supported
height profiles and compact polynomial tests vanish.

The proof fixes an angular test and integrates in the compact variable.
Continuity of parameter-dependent integration on the compact group gives
a continuous coefficient on height space. The profile separation theorem in
`GeneralLinearCuspidalDatumProfileSeparation` makes this coefficient zero
almost everywhere. Full support gives pointwise vanishing.

At each height, the angular pairing is continuous in the uniform norm.
The annihilator contains the complex linear span of the tests, which is dense
by `compactPolynomialTestDensity` in `AdelicBlockCompactPolynomialDensity`.
Pairing the angular slice with itself gives a zero integral of its squared
modulus. Continuity and full support of the compact measure give vanishing at
every angular point.
