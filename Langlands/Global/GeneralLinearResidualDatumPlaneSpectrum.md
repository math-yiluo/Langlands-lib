# Spherical spectrum on the Mellin plane of a cuspidal datum

For a fixed section of a cuspidal datum, suppose a real linear map $H$ sends
its block height vector to the Mellin height coordinates for the chosen map
$e$ of real parameters. `IsDatumPacketContour.exists_heightMap` obtains such
an $H$ from the contour hypotheses by taking a linear left inverse of the
injective coordinate map $\Phi$ and composing it with the centre projection
`datumCentreMap`.

`datumPlaneSpectrum` takes the multiset union of the block spectra multiplied
by the corresponding `datumBlockPhase` at the shifted parameter
$\sigma+2\pi i t$. Given cuspidal presentations with irreducible admissible
components, `hasDatumSectionHeckeSpectrum_of_heightMap` proves the standard
Hecke equations at each place of right spherical invariance outside the
exceptional sets of these presentations.

The proof writes the real and imaginary parameter pairings as Euclidean inner
products using `realParameterPairing_eq_inner_mellinHeightCoordinates`.
Expanding the inner products identifies the parameter twist with the section
times `datumHeightWeight`. The comparison `adelicHomeomorph_ofPlace` converts
insertion on group scheme points into insertion of a matrix. The result then
follows from `isBlockHeckeWeight_datumHeightWeight` and
`IsBlockHeckeWeight.standard_integral`.

`datumPlaneSpectrum_ofTuple` indexes each entry by its block and its index
within that block. Summing singletons over the dependent sum of these index
sets gives the same multiset, including repeated entries.
`eventually_datumContourSpectrum` thus supplies tuples at almost every finite
place for `datumContourSpectrum`, simultaneously for every real shift and
imaginary parameter. It uses finite smoothness through
`eventually_datumSection_spherical` and removes the finitely many exceptional
sets of the blocks.
