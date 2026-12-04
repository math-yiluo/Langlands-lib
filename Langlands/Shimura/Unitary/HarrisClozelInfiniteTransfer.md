# A common archimedean Hilbert constituent gives infinite transfer

`isInfiniteTransfer_of_commonConstituent` assembles the archimedean clause
`IsInfiniteTransfer` of `HarrisClozelGlobalJLStatement` and of the global transfer
`HasGlobalTransfer`, for any central division algebra over a number field. It uses
isometric intertwiners of one irreducible archimedean representation into both
adelic restrictions. The division action is
read in the chart `infiniteDivisionChart` induced by a matrix isomorphism of its
algebra over the infinite adeles.

Lean takes the range of the intertwiner into the general linear representation.
The range is closed because the source is complete. A closed invariant subspace
of the range pulls back to a closed invariant subspace of the source, hence is
either zero or the whole range. The inverse isometry of the source onto its range,
followed by the intertwiner into the division representation, supplies the
isometric intertwiner required by `IsInfiniteTransfer`.

`isInfiniteTransfer_of_canonicalConstituent` applies this construction given
isometric occurrences in the canonical cuspidal closure and the division
summand. The general linear occurrence takes values in the range of the
canonical completion embedding from `HasCanonicalRealizationCompletion`.
Its inverse isometry onto that range gives an occurrence in the band completion.
The identity `GeneralLinearGroupPoints.adelicHomeomorph_ofInfinite` converts the
intertwining equation to matrix adelic coordinates. The division occurrence
restricts to the subrepresentation by keeping the same vectors with their
membership proofs, which preserves their norms.

`isInHeckeClass_of_commonConstituent` uses the range of the same general
linear isometry to witness the archimedean clause of `IsInHeckeClass`.
It checks the intertwining equation on the range by writing its vectors
as images of vectors in the common representation. The finite-place
clause is supplied by the spherical characters.
