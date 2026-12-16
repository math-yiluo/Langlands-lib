# Spherical words for the corrected outside factors

This module combines the local argument of `KPTraceCorrectedWord` with
`MatchingWithTail.words`. It extends the use of spherical Hecke words in
the comparison of Flicker and Kazhdan (1986), §§19–20, to finitely many
changes of the lifted level.

For a family of `CorrectedPlaces` with local automorphisms $e_w$,
`CorrectedPlaces.coordinate` uses the embedding $J_w e_w$ in the local
factor of the restricted product. The coordinate is a homeomorphism by
`localCoverChange_homeo` and the original coordinate homeomorphism.
`CorrectedPlaces.Units` requires the outside linear tests to be the scaled
units and the cover tests to be their corrected counterparts, with the
specified measures on the centres.

Suppose the central averages come from `RealizesTensor`, the original
factors satisfy `MatchingWithTail` and the outside factors satisfy this
unit condition. Assume rank at least two and
`KPSphericalOrbitalTransferStatement`. Then
`RealizesTensor.matchingCorrected` gives `MatchingFactors` for every
finite ordered word of the standard spherical tests and their adjoints,
with the stated Haar measures and uniformizers.

The proof obtains continuity of each cover central character directly
from the single-place restriction of the global character via
`continuous_restrictedCentre`. The character identities and the linear
unramifiedness in `MatchingWithTail` give the hypotheses of
`correctedSphericalPair`. Unfolding the two kinds of Hecke letters now
identifies the local comparison with `correctedWordMatch`. The three
inputs to `MatchingWithTail.words` thus hold even at an outside place
where the original cover character is ramified on the lifted level.
