# Coordinate identities on the geometric generic overlap

Let `Z` be the geometric generic fibre of the punctured tame chart `t ≠ 0` over the strict
henselization of the target trait. This module builds the maps from `Z` used to compare the
Fourier kernel at infinity with the tame kernel, and proves the coordinate identities between
them.

`tameInfinityPuncturedGeometricToOpen` is the projection of `Z` to the punctured chart, and
`tameInfinityPuncturedGeometricToChart` its composite with the inclusion into the tame chart.
`tameInfinityPuncturedGeometricToSourceGm` is the map to the punctured source line with
coordinate `x = 1/t`. Over the geometric generic point the uniformizer `t'` is a unit, and `t`
is a unit on the punctured chart.

`tameInfinityPuncturedGeometricToPlane` maps `Z` to the affine Fourier plane by `x = 1/t` and
`x' = 1/t'`. Its first coordinate factors through the punctured source line
(`tameInfinityPuncturedGeometricToPlane_fst`), and it is compatible with the maps to the base
field (`tameInfinityPuncturedGeometricToPlane_over`). Followed by the inclusion of the affine
plane, it equals the projection of `Z` to the compactified Fourier plane
(`tameInfinityPuncturedGeometricToPlane_comp`). The proof uses the transition `x = 1/t` between
the charts of each projective line.

On the tame chart, `tameInfinityProductCoordinate` is the product `tt'`. Its nonvanishing locus
carries the tame kernel. On that open, `tameInfinityKernelOpenToGm` is the Kummer map `t` to the
punctured line and `tameInfinityKernelArtinSchreierFunction` is `1/(tt')`. These are the maps
used in the definition of `tameInfinityKernel`. The pullback of `tt'` to `Z` is a unit, so `Z`
maps to this open (`tameInfinityPuncturedGeometricToKernelOpen`), lifting the projection to the
tame chart (`tameInfinityPuncturedGeometricToKernelOpen_comp`) over the base field
(`tameInfinityPuncturedGeometricToKernelOpen_over`). Inverting the affine source coordinate
recovers the Kummer coordinate (`tameInfinityPuncturedGeometricToKernelOpen_comp_gm`).

`tameInfinityPuncturedGeometric_pairing` states that the pullback of the pairing `xx'` from the
affine plane equals the pullback of `1/(tt')` from the kernel open. Both pullbacks multiply the
pullback of `tt'` to one. A private lemma derives the identity from these two inverse relations
for arbitrary schemes and maps, and the theorem applies it to the maps above.

These are the substitutions in Laumon 1987, (2.5.3.1)–(2.5.3.2), printed pp. 165–167.
