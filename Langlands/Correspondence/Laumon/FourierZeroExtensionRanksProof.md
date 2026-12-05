# The lissity and ranks of the transform of an extension by zero

`Langlands.Henniart.Laumon.fourierZeroExtensionRanks` proves
`Langlands.Henniart.Laumon.FourierZeroExtensionRanksStatement` of
`Langlands.Correspondence.Laumon.FourierRanks`. That statement is Corollaire (2.3.1.3) of
G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil*, Publ. Math. IHÉS 65 (1987), p. 159, for `K = j_!F[1]`. Let `ψ ≠ 1`, `F` a lisse sheaf on
`𝔾_m`, `M = FTψ(j_!F[1])[−1]` and `V` the local monodromy of `F` at `∞`. The statement has five
cases. Each case says where `M` is lisse in degree `0`, on `A' − {0'}` or on all of `A'`. It also
gives the generic rank of `M`, and in the first three cases its stalk rank at the origin. These
values are expressed through the rank `r(F)` and the Swan conductors `s_0(F)` and `s_∞(F)`.

## Proof

The theorem applies `fourierZeroExtensionRanks_of_inputs` to proofs of its eleven inputs.
`fourierZeroExtensionRanks_of_inputs` is the proof of `FourierZeroExtensionRanksReductionStatement`
(module `Langlands.Correspondence.Laumon.FourierZeroExtensionInputs`) in
[FourierZeroExtensionReductionProof.md](FourierZeroExtensionReductionProof.md). It follows
Laumon's deduction of the corollary from Proposition (2.3.1.1), pp. 158–159, and Corollaire
(2.3.1.2), p. 159. Every input is a theorem of the Library:

| Input statement | Theorem | Module |
| --- | --- | --- |
| `LocalTermsStatement` | `localTermsStatement` | [LocalTermsProof](LocalTermsProof.md) |
| `ZeroExtensionLocalTermsStatement` | `zeroExtensionLocalTerms` | [ZeroExtensionLocalTermsProof](ZeroExtensionLocalTermsProof.md) |
| `FourierLocalRankStatement` | `fourierLocalRank` | [FourierLocalRankProof](FourierLocalRankProof.md) |
| `FourierLissityAtFinitePointsStatement` | `fourierLissityAtFinitePoints` | [FourierLissityAtFinitePointsProof](FourierLissityAtFinitePointsProof.md) |
| `ZeroExtensionPerverseStatement` | `zeroExtensionPerverse` | [ZeroExtensionPerverseProof](ZeroExtensionPerverseProof.md) |
| `PerverseLisseOpenStatement` | `perverseLisseOpen` | [PerverseLisseOpenProof](PerverseLisseOpenProof.md) |
| `ZeroExtensionPullbackStatement` | `zeroExtensionPullback` | [ZeroExtensionPullbackProof](ZeroExtensionPullbackProof.md) |
| `LisseMonodromyRankStatement` | `lisseMonodromyRank` | [LisseMonodromyRankProof](LisseMonodromyRankProof.md) |
| `FourierZeroExtensionInfinitySlopeBaseChangeStatement` | from `infinitySlopeBaseChange`, see below | [InfinitySlopeBaseChangeProof](InfinitySlopeBaseChangeProof.md) |
| `TameZeroSwanStatement` | `tameZeroSwan` | [TameZeroSwanProof](TameZeroSwanProof.md) |
| `FourierLineFinitePointsStatement` | `fourierLineFinitePoints` | [FourierLineFinitePointsProof](FourierLineFinitePointsProof.md) |

The slope base change input is the one step that is not a plain citation.
`FourierZeroExtensionInfinitySlopeBaseChangeStatement` and `InfinitySlopeBaseChangeStatement`
(module `Langlands.Correspondence.Laumon.InfinityMonodromyProperties`) assert the same equality of
slope-summand dimensions at `∞` for a complex on `A` and its pullback along a finite extension
`k ⊂ k₁`. The first assumes in addition `ringChar k₁ ≠ ℓ`. The lemma
`fourierZeroExtensionInfinitySlopeBaseChange_of_infinitySlopeBaseChange` therefore derives the
first from the second by dropping that hypothesis. It is applied to `infinitySlopeBaseChange`.

The theorem `fourierZeroExtensionRanks` holds in the universe `u` of the statement and depends only
on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
