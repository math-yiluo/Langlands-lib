# Poles of the normalized transposition of two square-integrable blocks

`discretePairPoles` proves `DiscretePairPoleStatement`, the p-adic case of
Mœglin and Waldspurger, *Le spectre résiduel de GL(n)* (1989), §I.4,
Lemma (i), pp. 611–612.

Let \(z=s_0-s_1\) and let \((\rho,t)\) and \((\rho',t')\) be the two
square-integrable parameters of `DiscretePairPoles`. The poles occur
precisely when the cuspidal ranks agree and all three conditions
\[
  \rho' \simeq \rho\otimes|\det|^{i\,\mathrm{Im}(z)},\qquad
  \mathrm{Re}(z)-(t+t')\in\mathbb Z,\qquad
  -(1+t+t')\le\mathrm{Re}(z)<-|t-t'|
\]
hold. Each pole is simple.

## Tempered holomorphy

The proof first derives the inverse relation `hinv` for adjacent swaps.
`Shahidi.leviPinnedLocalCoefficientReduction` combines the uniform gamma
factor comparison with the pinned evaluation. The reductions
`squareIntegrableGammaCompositionLeviReduction`,
`twoBlockGammaCompositionReduction` and `normalizedAdjacentInverseReduction`
then give the inverse relation. This is the same input used to prove
`normalizedCocycle` in `CocycleProof`.

The adjoint identity `adjoint` and `hinv` give holomorphy for an
adjacent swap of unitary blocks at zero real gap by
`adjacentUnitaryHolomorphy_of_adjoint_inverse`. For positive gaps the
proof uses `temperedStrictHolomorphy`. Applying `temperedHolomorphyReduction`
with these results, `normalizedCocycle`, existence of unnormalized
presentations and existence of inversion pair factors gives `hT`, the
holomorphy and nonvanishing assertion for tempered blocks with nonnegative
real gaps on inversions.

## Location and order

`langlandsQuotientImage_of_temperedHolomorphy hT` identifies the image
of the longest operator in the decreasing chamber. The proof applies
`discretePairPoleReduction` to the cocycle, `hT`, this image theorem and
`discretePairSimplePole`.

For \(\mathrm{Re}(z)\ge 0\), tempered holomorphy applies directly. For
\(\mathrm{Re}(z)<0\), the displayed conditions characterize linkage of
the twisted segments. In the unlinked case, irreducibility on the
exchanged slice gives holomorphy. In the linked case, regularity would
make the reverse operator surjective by the cocycle. Its image is
irreducible by the image theorem, contradicting reducibility of the
induction of linked segment heads.

Finally `discretePairSimplePole` gives a family regular at \(s\) that
represents the operator multiplied by \(1-q^{z-(s'_0-s'_1)}\) at the
variable parameter \(s'\), with equality after clearing denominators.
The factor has a simple zero at \(s\), so together with failure of
holomorphy this proves the claimed order.
