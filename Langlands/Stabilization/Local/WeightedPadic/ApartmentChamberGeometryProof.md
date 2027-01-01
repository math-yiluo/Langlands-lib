# Assembling the rational chambers on a fixed apartment

`apartmentChamberGeometry` proves `ApartmentChamberGeometryStatement`.
The extension of the based action through the Levi shows that the torus
is maximal split in the ambient group. `apartmentChamberFrame` gives the
frame, its character pairing, and the orthogonality identity. The period
on rational characters supplies a `FixedCentralProjection`.

Every fixed central vector has a preimage in the Euclidean apartment by
the fixed space property, and this preimage belongs to the Levi flat by
definition (`ApartmentChambers.full`). For a functional on rational
characters, take such a preimage of its fixed central projection. Its
pairings with fixed characters agree with those of the frame projection.
Separation in the frame identifies the two vectors
(`ApartmentChambers.project_eq`). The apartment roots agree with the Riesz
vectors by their pairings. Together these facts give `ProjectedChambers`.

Apply `ProjectedChambers.face` to each chamber to obtain an integral
representative. The centralizer theorem for the full flat identifies the
ambient centralizer with the given Levi. `SchemeParabolic.exists_dynamic`
then realizes the parabolic and its radical. Coverage gives the base
radical and accounts for every compatible chart, while the root signs
separate the rational radicals. The projected chamber results give the
central points and the contraction criterion. Finally
`apartmentChamberWall` uses the same face representatives and the frame's
orthogonality to produce all wall witnesses. The resulting geometry
retains the projection, the dynamic descriptions, fixedness, and the
centralizer identities.
