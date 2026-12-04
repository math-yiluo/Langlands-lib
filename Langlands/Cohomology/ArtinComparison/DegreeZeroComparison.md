# Degree-zero Artin comparison for smooth complex schemes

`artinComparisonUnit` proves `ArtinComparisonUnitStatement`: for every
smooth quasi-compact complex scheme \(X\) and commutative ring \(R\), the
unit of the adjunction between the étale inverse image to the classical
complex point space and the classical direct image is an isomorphism at
every finite locally constant étale sheaf of \(R\)-modules. It applies
`artinComparisonUnit_of_connectedAnalytification`, whose hypothesis
`ConnectedAnalytificationStatement` is supplied by
`connectedSpace_complexPoints_of_smooth`.

`degreeZeroCohomologyComparison` is the resulting natural isomorphism,
on finite locally constant étale sheaves of \(R\)-modules, between zeroth
étale cohomology and zeroth ordinary cohomology of the classical inverse
image on the complex points. It is `cohomologyZeroIsoOfUnit` applied to
the unit isomorphism. This is the case of degree zero of the comparison
theorem of SGA 4, Exposé XI, Théorème 4.4 (printed pp. 74–75, PDF
pp. 77–78), and of J. S. Milne, *Étale Cohomology* (1980), III §3,
Theorem 3.12 (printed p. 117, PDF p. 131).

Milne treats the case \(i = 0\) of Theorem 3.12 in the discussion before
Lemma 3.14 (printed pp. 117–118, PDF pp. 131–132). For constant finite
coefficients it says that a smooth complex scheme has the same number of
connected components in the Zariski and complex topologies. The Lean proof
uses the same geometric fact in another form.
`connectedSpace_complexPoints_of_smooth` proves that a connected smooth
complex scheme has connected complex points. Through
`ConnectedAnalytificationStatement` this is applied to connected étale
objects over which the sheaf is constant. On such an object the unit is
compared on the constant sheaf of a finite module.
