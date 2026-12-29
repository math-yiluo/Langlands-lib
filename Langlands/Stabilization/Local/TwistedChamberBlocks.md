# Common trace blocks from rational chamber systems

Mœglin–Waldspurger, vol. 2, VIII.1.8, proof of (1)–(2), p. 952,
uses the smoothness and rationality of weighted characters with
the allowed poles of VIII.1.2, p. 936. `TwistedChamberBlocksStatement`
connects the fixed spaces of the Library's
[rational weighted characters](WeightedPadic/RationalWeightedCharacter.md)
to the [block criterion](TwistedBlockSpectrum.md) for that step.
This is a sufficient condition derived for the nonarchimedean case.

Fix a level \(l\) of a [tempered tower](TwistedTemperedTower.md).
Work in its given height frame. For every \(g>l\), assume that the
family \(J_l^g\) is a weighted family in a `RationalChambers` system.
This fixes the twisted induced action on normalized sections, the
weight on every full fixed space and the trace against the ambient
measure \(dg\). Assume `TwistedInductionStatement` of
[TwistedInduction](WeightedPadic/TwistedInduction.md), in particular
its compact polynomial formula with the phase of the chosen origin.

`CofinalBlocks` requires, for every tempered presentation and every
identity neighborhood in the ambient group, a contained open subgroup
with a [full fixed-space block](WeightedPadic/BlockRegularity.md).
The block denominator must divide a product of allowed polar factors
in the sense of `ClearsByCoroots`, using the supplied rays \(r\).
This includes an assumption about the available levels inside the
compact subgroup of the base chart. The regular open dense parameter
set may depend on the block. No factorization of an arbitrary block
denominator is asserted.

Then each \(J_l^g(\tau)\) itself belongs to `blockCharacters`.
In particular a single collection of blocks for this presentation
covers every finite-dimensional subspace of sections, with compatible
weights and a common dense regular set. The dense set need not be open.
The dual coordinate change in the given frame is the identity, so
the conclusion supplies `TemperedTower.Blocks` in these coordinates
for [ordinary theta](TwistedTemperedTheta.md).
