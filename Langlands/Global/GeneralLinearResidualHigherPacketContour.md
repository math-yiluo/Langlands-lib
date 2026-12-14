# A common contour for Hecke translates of cuspidal datum packets

`IsDatumPacketContour` records a real relative parameter map $e$, an
injective map $\Phi$ from Euclidean Mellin heights to block heights, and
a real shift $\sigma$. The map $\Phi$ must take the Mellin coordinates to
the projected block height at every group point. The series at the shift
must have a summable majorant on each compact set.

For a section of a tuple of split-trivial cuspidal realizations,
`exists_datumPacketContour` obtains a majorant threshold from the
automorphy of the section and `exists_shiftedEisensteinMajorants`.
It chooses a regular relative parameter above this threshold by
`relativeRegularParameters_nonempty`, expresses it in coordinates from
`exists_relativeSplitHeightTransform`, and uses `exists_cuspidalDatumCoordinates`
for the height map. Thus the same choice works for every smooth compact
profile and every finite place.

`IsDatumPacketContour.wavePacket` applies the majorant on singletons and
`compactHeightWavePacket_eq_cuspidalDatumPacket` to identify the wave
packet with the pseudo-Eisenstein series. The lemma `difference` then
transfers a finite translate equation on the twisted section to an equation
on packets by `compactHeightWavePacket_difference_plane`.

In `pairing_zero`, assume that the local orbit of the twisted section at
each frequency $t$ is spherical and convolution against a standard Hecke
function has value $M(t)$ times the section. Let $c$ be the corresponding
Hecke scalar on the canonical vector. For two smooth compact profiles
whose Mellin coefficients after restriction by $\Phi$ satisfy
$b'(t)=(M(t)-c)b(t)$, the second packet pairs to zero with that vector.
Indeed, every corner sampling computes the local integral, so `difference`
gives the identity required by `datumProfilePairing_heckeDifference_zero`.
This result assumes both the local convolution formula and the relation
between the Mellin coefficients.
