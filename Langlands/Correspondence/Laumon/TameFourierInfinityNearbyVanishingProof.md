# Proof of the nearby-stalk vanishing at the pair of tame infinities

`tameFourierInfinityNearbyVanishing` proves `TameFourierInfinityNearbyVanishingStatement`
from [the local tame Fourier transform](LocalTameFourier.md). For a nontrivial Kummer
character and a nontrivial additive character, the nearby stalk of the generic direct image
vanishes at the target origin, and the nearby stalk of the tame Fourier kernel vanishes at the
source origin.

The proof is one application. It applies `tameFourierInfinityNearbyVanishingReduction`
from [the isolation at the pair of tame infinities](TameInfinityIsolation.md) to
`infiniteFourierLisseVanishing` from
[the lisse-locus vanishing at infinity](InfiniteChartLisseVanishingProof.md). That theorem
proves `InfiniteFourierLisseVanishingStatement`: the vanishing cycles of the Fourier kernel at
infinity vanish over the lisse locus.

The reduction proves the target-origin vanishing from the generic direct-image formula and
constant-family specialization. It proves the vanishing off the source origin from the lisse
vanishing, comparing the tame kernel with the Fourier kernel at infinity on the open `t ≠ 0`.
The isolated-summand lemma then transfers the target-origin vanishing to the source origin.
This is the argument of Laumon 1987, (2.5.3.1)–(2.5.3.2), printed pp. 165–167, with
SGA 4½, *Th. finitude*, Corollary 2.16, printed p. 243, for the specialization step.
