# Transcription from `(⁰G)⁰` to the signed numerator on `G`, and assembly of part (a″)

Lean module: `Langlands.Representation.RealReductive.LimitOfDiscreteSeriesNumeratorTranscriptionProof`.

This module proves `Langlands.RealReductive.LimitOfDiscreteSeriesNumeratorTranscriptionStatement`
(module `LimitOfDiscreteSeriesCartanNumeratorReductionStatement`) for every `R`, as
`Langlands.RealReductive.limitOfDiscreteSeriesNumeratorTranscription`, at the statement's universe
parameters `u`, `v`, with no added hypothesis.

## Mathematical content

In the reduction of the compact-Cartan character formula for limits of discrete series
(Knapp, *Representation Theory of Semisimple Groups*, proof of Theorem 12.26(a), p. 462), the
formula is first available on a compact Cartan subgroup of the identity component `(⁰G)⁰`, and
must then be written on the ρ-cover of an elliptic Cartan subgroup of `G`. The statement
`LimitOfDiscreteSeriesNumeratorTranscriptionStatement R` (module
`LimitOfDiscreteSeriesCartanNumeratorReductionStatement`) is this transcription. It is one of the
three inputs of the reduction `LimitOfDiscreteSeriesCartanNumeratorReductionStatement R`.

The transcription has two steps.

1. **From `(⁰G)⁰` to `⁰G`.** When `⁰G` is connected, the theorem
   `RealReductiveGroup.isCompactCartanCharacterFormula_of_identityComponent` (module
   `IdentityComponentCompactCartanFormula`) turns the formula for the identity-component group
   `R₀.identityComponent` on a subalgebra `𝔱` into the formula for `R₀ = R.zeroReductive hR` on
   the subalgebra `R₀.identityComponentSubalgebra 𝔱`. That subalgebra has the same elements of
   `𝔸` as `𝔱`.
2. **From `⁰G` to `G`.** `zeroGroupNumeratorTranscription` (module
   `ZeroGroupNumeratorTranscription`) writes the formula for `R₀` on a compact Cartan subalgebra
   `𝔱 ⊆ 𝔥` as the signed alternating expansion `HasSignedCartanNumerator 𝔥 P₀ P` on the ρ-cover of
   the Cartan subgroup of `𝔥`. It assumes three statements of the module
   `DiscreteSeriesCartanParameterReductionStatement`:
   - `EllipticCartanSubgroupExpStatement R`: every element of the Cartan subgroup of an elliptic
     Cartan subalgebra is an exponential;
   - `EllipticCartanWeylSignStatement R`: `ε_I(w) = det(Ad(n)|_𝔥)`;
   - `CartanRootSpaceFinrankStatement R`: the root spaces of a θ-stable Cartan subalgebra are
     one-dimensional.

All three hold for every `R`: `ellipticCartanSubgroupExp` (module
`EllipticCartanSubgroupExpProof`), `ellipticCartanWeylSign` (module `EllipticCartanWeylSignProof`),
and `finrank_cartanRootSpace_eq_one` (module `CartanRootMultiplicity`). The transcription
therefore holds for every `R`.

The reduction also needs the transfer `IdentityComponentRegularCharacterTransferStatement R`.
The Library proves it for every `R` (`identityComponentRegularCharacterTransfer`). So part (a″),
`LimitOfDiscreteSeriesCartanNumeratorStatement R`, follows from one remaining input: the character
formula of the limits on the identity component of `⁰G`
(`LimitOfDiscreteSeriesCompactCartanCharacterStatement`).

## Main declarations

- `cartanRootSpaceFinrank R : CartanRootSpaceFinrankStatement R`.
- `limitOfDiscreteSeriesNumeratorTranscription R :
  LimitOfDiscreteSeriesNumeratorTranscriptionStatement R`.
- `limitOfDiscreteSeriesCartanNumerator_of_compactCartanCharacter R hST :
  LimitOfDiscreteSeriesCartanNumeratorStatement R`. Here `hST` gives
  `LimitOfDiscreteSeriesCompactCartanCharacterStatement` for
  `(R.zeroReductive (connectedRealPointsInnerType 𝔸 G R hconn)).identityComponent` for every
  `hconn : R.IsConnectedRealPoints`.
- `limitOfDiscreteSeriesCartanNumeratorRankOne_of_compactCartanCharacter R hST :
  LimitOfDiscreteSeriesCartanNumeratorRankOneStatement R`, the same for split rank at most one, with
  `hST : LimitOfDiscreteSeriesCompactCartanCharacterRankOneStatement R`.

## Proof

`cartanRootSpaceFinrank` applies `finrank_cartanRootSpace_eq_one`.

For `limitOfDiscreteSeriesNumeratorTranscription`, take the data of the transcription statement.
Step 1 turns the formula on `R₀.identityComponent` for `𝔱` into the formula for `R₀` on
`𝔱' = R₀.identityComponentSubalgebra 𝔱`. Write `e = R₀.identityComponentSubalgebraEquiv 𝔱 : 𝔱 ≃ₗ 𝔱'`;
it does not change the underlying element of `𝔸`. The new formula has parameter `lam₀ ∘ e⁻¹`
and positive system `{β ∘ e⁻¹ : β ∈ Δ}`. By `isCompactCartan_identityComponentSubalgebra`, `𝔱'`
is a compact Cartan subalgebra of `R₀`. Because `e` keeps elements of `𝔸` fixed, two facts pass
from `𝔱` to `𝔱'`: every element lies in `𝔥`, and the positive system is the set of restrictions
of the roots in `P₀`. For the second fact, a form `α'` on `𝔱'` given as a restriction is the image
of `α' ∘ e`, which lies in `Δ`. Step 2 (`zeroGroupNumeratorTranscription`, with
`ellipticCartanSubgroupExp R`, `ellipticCartanWeylSign R` and `cartanRootSpaceFinrank R`) then
gives `lam` on `𝔥` with `R.HasSignedCartanNumerator 𝔥 P₀ P Θ lam`,
and `lam` agrees with `lam₀ ∘ e⁻¹` on `𝔱'`. Applying this to `e X` shows that `lam` agrees with
`lam₀` on `𝔱`.

The two assembly theorems apply `limitOfDiscreteSeriesCartanNumeratorReduction` and
`limitOfDiscreteSeriesCartanNumeratorRankOneReduction` (module
`LimitOfDiscreteSeriesCartanNumeratorReductionProof`) to `hST`,
`identityComponentRegularCharacterTransfer R` and `limitOfDiscreteSeriesNumeratorTranscription R`.
