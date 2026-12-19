# Endoscopic transfer on the affine tests of the disc

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.11, pp. 54–55,
the map of local Picard groups comes from the transfer on regular
centralizers. This module computes the preceding group scheme map in
split cameral coordinates. It uses the affine tests of the entire disc,
including tests with nilpotents.

For an endoscopic arc \(a\), `arcRootIso` gives the coordinates of the
endoscopic group. On the ambient group, `transferArcRootIso` first identifies
the pullback along the composite arc with the iterated pullback along
the map of characteristic bases and then along \(a\). This is the same
identification used in `endoscopicTransfer`. Restriction of scalars for
both steps gives ambient root coordinates on the resulting test.

`PointSquare` expresses compatibility of two such coordinate systems
with a given map on tests. `arcRootIso_transfer` proves this compatibility
for `endoscopicTransfer` and restriction of equivariant maps to the
endoscopic cameral cover. First `isTransfer_transferScheme` and
`transferOnPoints_comp` give the formula on the endoscopic base.
`scalarIso_comp` then carries the formula to the disc.
