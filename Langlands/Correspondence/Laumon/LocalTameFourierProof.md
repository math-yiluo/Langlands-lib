# The local Fourier transforms of tame inputs

The module `Langlands.Correspondence.Laumon.LocalTameFourierProof` proves
`LocalFourierTameVanishingStatement` ([statement](LocalTameFourier.md)) as the theorem
`Langlands.Henniart.Laumon.localFourierTameVanishing`.

## Statement

The statement is the tame case of Laumon, *Transformation de Fourier, constantes d'équations
fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987), Théorème (2.4.3)(i) b),
(ii) b) and (iii) b), proved in (2.5.1)–(2.5.3.1), printed pp. 165–167. Let `k` be a finite
field, `ℓ ≠ char k` a prime, `ψ` a nontrivial character of `k` with values in `Q̄_ℓ`, and `S` a
`LocalFourierSystem` over `k`. For every lisse `ℓ`-adic sheaf `V` on a punctured end on which
the wild inertia acts trivially (`IsTameEndLisse`):

- if `V` lives at `0`, the local transform `F^(0,∞')(V)` is a finite module whose rank is the
  rank of the monodromy representation of `V`, and every element of the wild inertia
  `endWildInertia k` acts on it by the identity;
- if `V` lives at `∞`, the same holds for `F^(∞,0')(V)`, and `F^(∞,∞')(V)` is zero.

## Proof

The theorem `localFourierTameVanishingAssembly` ([module](LocalTameFourierAssembly.md)) proves
`LocalFourierTameVanishingAssemblyStatement`: six statements together imply
`LocalFourierTameVanishingStatement`. The proof applies it to Library theorems proving these six
statements, in the order of its hypotheses.

| Statement | Statement page | Theorem | Proof module |
| --- | --- | --- | --- |
| `LocalFourierExactStatement` | [LocalFourierComparison](LocalFourierComparison.md) | `localFourierExactReduction localFourierConcentration` | [LocalFourierExactReduction](LocalFourierExactReduction.md) |
| `LocalFourierConcentrationStatement` | [LocalFourierComparison](LocalFourierComparison.md) | `localFourierConcentration` | [LocalFourierConcentrationProof](LocalFourierConcentrationProof.md) |
| `TameLocalFourierConstantExtensionStatement` | [LocalTameFourierReduction](LocalTameFourierReduction.md) | `tameLocalFourierConstantExtension` | [TameLocalFourierConstantExtensionProof](TameLocalFourierConstantExtensionProof.md) |
| `LocalFourierTameCharacterStatement` | [LocalTameFourier](LocalTameFourier.md) | `localFourierTameCharacter` | [LocalFourierTameCharacterProof](LocalFourierTameCharacterProof.md) |
| `TraitSpecializationTriangleStatement` | [TraitSpecialization](TraitSpecialization.md) | `traitSpecializationTriangleExists` | [TraitSpecializationTriangleProof](TraitSpecializationTriangleProof.md) |
| `LocalFourierBaseLineTensorStatement` | [LocalFourierBaseChange](LocalFourierBaseChange.md) | `localFourierBaseLineTensor` | [LocalFourierBaseLineTensorProof](LocalFourierBaseLineTensorProof.md) |

Exactness enters through `localFourierExactReduction`, which proves
`LocalFourierExactReductionStatement` ([statement](LocalFourierExactReductionStatement.md)):
concentration implies exactness of the local transforms. It is applied to
`localFourierConcentration`.

In words, the inputs are: exactness of the local transforms, used in (2.5.1); the support,
degree-one concentration and continuous finite model of the local vanishing cycles, Proposition
(2.4.2.2), printed p. 163; the preservation of tame local Fourier stalks under a finite
extension of the constants, (2.5.2); the local transforms of the trivial character and of
nontrivial Kummer characters, (2.5.3.1); the specialization triangle of the henselian end trait,
of which the equivariant generic-fibre comparison is used; and the compatibility of the local
transforms with tensoring by the line of an unramified character pulled back from the
constants. The assembly reduces to the rank-one case after a finite extension of the constants,
as in Laumon's dévissage; its page describes that route.
