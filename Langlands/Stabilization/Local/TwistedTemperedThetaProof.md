# Proof of the ordinary spectral bounds on tempered traces

`twistedTemperedTheta` proves `TwistedTemperedThetaStatement` using
the common character tower `B.tower laws` constructed in
[TwistedTemperedTowerProof](TwistedTemperedTowerProof.md).
Two features of this construction enter at different steps. The cover
identifies traces and Fourier coefficients, which suffices to transfer
conjugation. The block criterion also needs an identification of entire
weighted families, supplied by `TemperedTower.weight`.

First `conjugates_of_covers` transports the assumed rational
conjugation formula to the common tower. The vanishing of the compact
class of a conjugation difference is already part of the hypothesis.
For a strict pair \(l<g\), choose a presentation mapping to the given
common index at \(l\). The trace formula for this
presentation applies to the compact test cut at the chosen height.
Its class is the height component of the image of the original
compact class by definition. For each strictly intermediate term,
use the coefficient formula for the same presentation. All other
summands are zero on both sides.

Apply [the spectral construction of ordinary maps](TwistedSpectralMapsProof.md)
with this conjugation identity. For a strict pair, representation
gives the required equations on every slice. The equivalence in
`TemperedTower.realization` identifies the value on every test
with the value of the compact restriction of the unique rational
solution. Extensionality gives equality of the maps.

The tower and the ordinary maps are now fixed. Choose a lower
level \(l\), a full lattice and a height identification with it.
For each \(g>l\) and common index, `TemperedTower.weight` identifies
the weighted family with that of a presentation. Pull back this
equality along any dual projection in the block criterion. The
assumption `B.Blocks` places the resulting family in the complex
span of the block characters.
[The block criterion](TwistedBlockSpectrumProof.md) gives
`CharacterTower.Rational`, recorded by `TemperedTower.Blocks.rational`. Apply
[the compact theta spectrum theorem](TwistedThetaSpectrumProof.md)
to this tower and these ordinary maps. Its two bounds use the span
of the range of `A.trace l`. The range equality in `realization`
replaces this set by `temperedTraces (G l)` in both bounds at once.
Thus in the reindexed chart the ordinary value on every test and
the compact theta value on every compact class have spectrum in
the same span for every index \(g\).
