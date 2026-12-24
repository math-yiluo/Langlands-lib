# Proof of the coherence of the χ-data embeddings at admissible choices from Tits facts

Module `Langlands.Endoscopy.TransferFactor.WeilCoherenceTitsProof`. It proves
`Weil.DeltaIIITwoChoiceCoherenceFromTitsStatement` of
`Langlands.Endoscopy.TransferFactor.WeilCoherenceTits`; the theorem is
`Langlands.Endoscopy.TransferFactor.Weil.deltaIIITwoChoiceCoherenceFromTits`.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
§§2.5–2.6: the χ-data embeddings are homomorphisms, well defined up to conjugation by the dual
torus. The Lean proof applies the Library's two results of §2.6 on each side.

## Proof

Assume `ChiChoiceChangeStatement` and `Weil.DeltaIIITwoChoiceTitsStatement`, and fix the data,
the points and admissible choices `c` as in `Weil.DeltaIIITwoChoiceCoherenceStatement`.

1. `Weil.DeltaIIITwoChoiceTitsStatement` gives, on each side, a reduced root pairing,
   `DualTits.SimpleLifts` and `IsDualTitsRigid`.
2. The field `deltaIIITwo` of `IsQuasiSplitChoice` gives a value of `Δ_III₂`; unfolding
   `IsDeltaIIITwoValue` yields `IsGaloisRootPairing` for `c.rootDatum` and `c.rootDatumH`, and
   unfolding `IsDeltaIIITwoCocycle` yields `IsDualSplitting` for
   `(L.group, c.rootDatum, c.base, c.dualTorus, c.rootHom, s₀)` and
   `(D.group, c.rootDatumH, c.baseH, c.dualTorus, c.rootHomH, sH)`.
3. On each side, the first conjunct of `IsChiEmbeddingCoherent` (multiplicativity) is
   `TransferFactor.chiEmbeddingMultiplicative` (module
   `Langlands.Endoscopy.TransferFactor.ChiEmbeddingMultiplicativeProof`) applied to these
   hypotheses, and the second (conjugacy by the dual torus) is
   `TransferFactor.chiEmbeddingConjugacy` (module
   `Langlands.Endoscopy.TransferFactor.ChiEmbeddingConjugacyProof`) applied to
   `ChiChoiceChangeStatement` and these hypotheses.

## Checks

The module compiles with no errors or warnings; `Weil.deltaIIITwoChoiceCoherenceFromTits` depends
only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
