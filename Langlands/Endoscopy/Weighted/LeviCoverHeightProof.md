# Proof of `LeviCoverHeightStatement`

The theorem `Langlands.Endoscopy.Weighted.leviCoverHeight` proves
`LeviCoverHeightStatement.{u, v, w, w'}` (module
`Langlands.Endoscopy.Weighted.CentralizerCover`) in all universes, with no added
hypothesis. The axioms used are `propext`, `Classical.choice` and `Quot.sound`.

The statement is the existence of actual Iwasawa heights on the preimage
\(L_{sc}\) of a face Levi subgroup \(L_Q\) of the connected centralizer \(D\) in
the simply connected cover of its derived group: height data on \(L_{sc}\) with
Levi subgroup \(R_{sc}\) and hyperspecial subgroup \(K_{SC} \cap L_{sc}(F)\),
compared with the actual heights on \(L_Q\) through an isometry satisfying
`IsLeviCoverComparison`, with the projection \(L_{sc} \to L_Q\), the projection
\(R_{sc} \to R\), the inclusion \(R_{sc} \subseteq L_{sc}\) as Levi map and the
identity automorphism. This is the passage to the simply connected cover in
J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann.
343 (2009), §4.4, pp. 144–147.

## Proof

The theorem only assembles results proved elsewhere in the Library:

1. `leviCoverHeightReduction` (module
   `Langlands.Endoscopy.Weighted.LeviCoverHeightReduction`) proves
   `LeviCoverHeightReductionStatement`: `LeviCoverHeightInputStatement`
   implies `LeviCoverHeightStatement`. The input statement (module
   `Langlands.Endoscopy.Weighted.LeviCoverHeightInputs`) is the conjunction of
   `LeviCoverPositionStatement` (the good position of \(K_{SC}\) with respect
   to \(L_{sc}\): models and the Iwasawa decomposition of \(L_{sc}(F)\)) and
   `LeviCoverCharacterStatement` (a positive multiple of every rational
   character of \(R_{sc}\) is the restriction of a character of \(R\), and a
   positive multiple of every character of \(R\) that restricts trivially to
   \(R_{sc}\) is the restriction of a character of \(D\)).
2. `leviCoverCharacter` (module
   `Langlands.Endoscopy.Weighted.LeviCoverCharacterProof`) proves
   `LeviCoverCharacterStatement`.
3. `leviCoverPositionReduction` (module
   `Langlands.Endoscopy.Weighted.LeviCoverPositionProof`) proves that
   `CoverLeviModelStatement` (reductive models of the preimages \(L_{sc}
   \supseteq R_{sc}\) in the simply connected cover) implies
   `LeviCoverPositionStatement`.
4. `CoverLeviModelStatement` is
   `GroupScheme.coverLeviModelReduction GroupScheme.simplyConnectedCoverModel
   GroupScheme.IntegralModel.torusCentralizerTorusModel`:
   - `coverLeviModelReduction` (module
     `Langlands.GroupScheme.IntegralModel.CoverLeviModelReduction`) proves
     that `SimplyConnectedCoverModelStatement` and
     `TorusCentralizerTorusModelStatement` imply `CoverLeviModelStatement`;
   - `simplyConnectedCoverModel` (module
     `Langlands.GroupScheme.IntegralModel.SimplyConnectedCoverModelProof`)
     proves `SimplyConnectedCoverModelStatement`;
   - `torusCentralizerTorusModel` (module
     `Langlands.GroupScheme.IntegralModel.TorusCentralizerTorusModelProof`)
     proves `TorusCentralizerTorusModelStatement`.

So the proof term is

```
leviCoverHeightReduction
  ⟨leviCoverPositionReduction
      (coverLeviModelReduction simplyConnectedCoverModel torusCentralizerTorusModel),
    leviCoverCharacter⟩
```
