# Spherical isolation in corrected coordinates

`KPTraceCoverData.CorrectedPlaces.Fixed` says that the image of a covering
operator on the automorphic quotient is fixed at each finite place outside
$S_0$ by the split maximal compact subgroup, acting via the modified
embedding at that place. This is the fixed image condition of
`CorrectedPlaces.wordIsolation`.

`CorrectedPlaces.left` proves left invariance of the restricted test tensor
under these elements when the outside factors are the prescribed units.
Lifting to the restricted product reduces the claim to a single coordinate,
where `correctedCoverUnit_left` applies. By `kpTraceNormalizedSplit_translate`,
this invariance descends through integration over the split centre. The
translation property of `kpTraceTensorOperator` then proves
`CorrectedPlaces.fixed`.

`RealizesTensor.isolateCorrected` derives the resulting comparison of
compression traces from `RealizesTensor.matchingCorrected` and
`RealizesTensor.exists_wordOperators`. It assumes spherical orbital transfer,
rank at least two, matching with a common tail, corrected outside units,
regularity of the two tests, compatible measures, cutoffs, uniformizers and
an orthogonal decomposition of the discrete spectrum. The coordinate
homeomorphisms give continuous embeddings for the word operators. The empty
word supplies the tensor hypotheses for the preceding fixed image result,
and the ordinary unit factors give the ordinary fixed image. The trace
identities for all words now give `CorrectedPlaces.wordIsolation` with
constant auxiliary parameter zero and multiplier one. Thus the ordinary
class weight equals the sum of covering compression traces in the specified
central eigenspace and the corresponding Satake fibre in these coordinates.
