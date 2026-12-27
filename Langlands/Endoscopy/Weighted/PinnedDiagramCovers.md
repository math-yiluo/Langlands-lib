# Matching from the original pinning and the three geometric covers

In Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§§5.2–5.4, pp. 147–154, the comparison of the centralizers uses
the original Borel and a torus identification through the ambient
simply connected cover. The construction here specializes this
comparison to a positioned unramified diagram of the given twisted
Levi model.

`DiagramOriginalPinning` takes a geometric pinning of the original
group with a chart from the reference torus. The torus inclusion must
agree with that through the Levi, and the positive Borel must lie in
the given parabolic. The twist is a base-preserving automorphism of
the pinned root datum inducing the reference action on cocharacters
in this chart.

`datum` uses the integral lattices of the pinning. `coord` is
postcomposition with the inverse chart, with inverse given by the
chart itself. Thus `refCoords` can use `actualReference` on the first
centralizer, where the induced endoscopic coordinate is the identity.
`borel` supplies the original Borel with identity root index map.
Its root evaluation follows from the pairing of the pinned root
datum and cancellation of the chart with its inverse.

For a regular row and a fixed base of the unramified diagram,
`GeometricTarget.CoveredDiagram` takes this original pinning, the two
bases with an ambient chamber and barred pinning, the three covers of
`DiagramBarredTori` including the endoscopic action condition,
quasi-splitness of the barred endoscopic group and the root and coroot
comparisons of `DiagramCoverTori.Rows`. It also requires the signed
centralizer and regularity tests of `DiagramReferenceRegular` for the
torsion coordinate and the target of that row.

`CoveredDiagram.roots` applies the Lie and parabolic constructions
to these same data. Both the fixed inclusion and the projection agree
by construction. The datum equivalence in the parabolic construction
is the identity, and its cocharacter compatibility is `coord_chart`.
Given the pinning and root norms of the reference, row data, the
matching classes statement and a regular diagram fibre,
`CoveredDiagram.exists_matching` applies `BarredRoots.exists_matching`.
It yields a matching family at the given position with precisely the
charts just constructed. Existence of the geometric input is a
separate hypothesis.
