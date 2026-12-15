# Complex factors through archimedean transfer

Given a splitting of the division algebra over the infinite adeles,
`divisionInfiniteInclusion` sends an infinite adelic matrix unit back
through the splitting, then through the affine units chart, and includes
the resulting infinite component in the full adelic group.

## Origin and proof

`IsInfiniteTransfer` provides a common closed constituent of the two
restrictions at infinity. `IsInfiniteTransfer.exists_boundedFactors`
uses the splitting and constituent it supplies. The adelic general linear
group splits into the commuting infinite and finite factors by
`AdelicGL.split`. For a norm-preserving irreducible Hilbert representation,
`HasBoundedOccurrence.inside_subspace` therefore carries any occurrence
along an infinite coordinate into the given closed constituent. Composing
with its isometric intertwiner into the division representation gives a
nonzero bounded intertwiner there.

`IsInfiniteTransfer.exists_complexFactors` applies this argument to the
cuspidal determinant-band completion using `adelicCompletion_irreducible`
and `adelicCompletion_norm`. For each complex place and each orientation,
`exists_complexFactor` supplies an isometric intertwiner from a representation
with the required infinitesimal character. The transported intertwiners on
the division side are all obtained for one splitting at infinity.
