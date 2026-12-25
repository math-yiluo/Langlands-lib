# Rationality of the Weyl tuples of the extended elliptic indices

`ellipticRationality` proves `EllipticRationalityStatement` for the
extended elliptic sets of Arthur, *A stable trace formula I. General
expansions*, §7, p. 93.

## From a global class to a polynomial

For a point on a component of \(G\), `GlobalKGroup.weylTuple_rationalAt`
identifies the Weyl tuple of its localization with the diagonal image of
its shifted adjoint characteristic polynomial. Suppose instead that the
representative \(x\) belongs to a quasi-split inner form. At each place
compare the local point of \(G\) with the localization of \(x\) in
the enlarged multiple group. Their Weyl polynomials agree by geometric
conjugacy (`MultipleGroup.GeometricallyConjugate.weylPolynomial_eq`).
`weylPolynomial_localize` expresses the second one as a scalar
extension from \(F\). The isomorphism to the completion respects
the \(F\)-algebra structure, giving the same diagonal formula. This is
`GlobalQuasiSplitTwist.MatchesPoint.weylTuple_eq`.

In either case the locus contains a point with that tuple. Choose
a representative in its ordinary semisimple class and use
`GlobalCentralTorus.Character.weylConstant` to compare this point
and any other point of the locus to the same representative. The
whole image is thus the indicated singleton, as recorded in
`GlobalCentralTorus.Character.GlobalPart.weylTuple_image`. This is the
first conclusion of the statement.

## Induction on the elliptic indices

An ordinary elliptic index comes from an orbital class containing
the localization of a global point. The basis condition `orbitalPart`
places the point in the locus of that index.

Induct on twice the derived dimension plus the indicator of failure
of quasi-splitness. The strict decrease in `coefficientRecursion`
includes the step to the quasi-split case at equal dimension. For an
extended endoscopic elliptic index, consider its two possible origins.

* A nonzero entry of an inverse transfer row from an ordinary elliptic
  index has the same semisimple part, by `transferRows`.
* For an image from an auxiliary group use closure of the collection
  to obtain the smaller family. `Uses` identifies the source index
  as stable elliptic in that family. Its part is global by induction.
  Apply the assumed `PreservesGlobalParts` for this image.

This proves the assertion for the extended endoscopic set. The
forward transfer rows preserve parts as well, giving the assertion
for the extended invariant set. The lower image polynomial condition
follows by taking the point witnessing membership in the singleton
image.

Finally, on an active part choose an index in the support of the
invariant elliptic input or the lower fibre. The support conditions
put the first index in the ordinary elliptic set or the image of the
second in the extended endoscopic elliptic set. The part is therefore
global. Admissibility of its locus gives admissibility of its
singleton polynomial image as required.
