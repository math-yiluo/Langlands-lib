# Proof of the coherence of the χ-data embeddings at admissible choices from pinned dual groups

Module `Langlands.Endoscopy.TransferFactor.WeilCoherencePinnedProof`. It proves
`Weil.DeltaIIITwoChoiceCoherenceFromPinnedStatement` of
`Langlands.Endoscopy.TransferFactor.WeilCoherencePinned`; the theorem is
`Langlands.Endoscopy.TransferFactor.Weil.deltaIIITwoChoiceCoherenceFromPinned`. It also proves
three general lemmas in the namespace `Langlands.Endoscopy.TransferFactor`.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
§2.1 (Tits representatives of Weyl group elements) and §§2.5–2.6 (the χ-data embeddings are
homomorphisms, well defined up to conjugation by the dual torus). The Lean proof applies the
Library's two results of §2.6 on each side.

## Lemmas

- `isDualSimpleTitsElement_congr`: if `x i = x' i`, then `IsDualSimpleTitsElement grp P j x i m`
  holds exactly when `IsDualSimpleTitsElement grp P j x' i m` holds. The predicate mentions the
  root homomorphisms only through `x i`.
- `isDualTitsRigid_of_simpleLifts`: for a finite index type, a reduced root pairing `P`,
  `DualTits.SimpleLifts grp b j x` and an injective `j`, the rigidity `IsDualTitsRigid grp P b j x`
  holds. Proof: two dual Tits elements for Weyl elements `ω`, `ω'` equal the representatives
  `DualTits.tits ω`, `DualTits.tits ω'` (`DualTits.eq_tits`). These act on `j(T̂)` by conjugation
  as `ω` and `ω'` (`DualTits.tits_conj`), so if the two elements act alike, injectivity of `j`
  shows that `ω` and `ω'` act alike on `T̂`. The action of the Weyl group on `T̂` is faithful
  (`DualTits.autDual_injective`), so `ω = ω'`, and the two elements are equal.
- `simpleLifts_of_pinnedDualGroup`: given `Cover.PinnedDualGroup.SimpleTitsExistsStatement`,
  `SimpleTitsUniqueStatement` and `BraidStatement`, a pinned dual group `D` of `(P, b)` realized
  in `L`, and `j`, `x` with `D.torusEmbedding = j` and `D.rootEmbedding i = x i` for every `i` in
  the support of `b`, the splitting `(j, x)` satisfies `DualTits.SimpleLifts L.group b j x`. The
  existence and uniqueness of the simple dual Tits elements and the braid relations for `D` are
  the three statements; `isDualSimpleTitsElement_congr` replaces `D.rootEmbedding` by `x` on the
  simple roots.

## Proof of the theorem

Assume `ChiChoiceChangeStatement`, the three Tits statements and
`Weil.DeltaIIITwoChoicePinnedStatement`, and fix the data, the points and admissible choices `c`
as in `Weil.DeltaIIITwoChoiceCoherenceStatement`.

1. `Weil.DeltaIIITwoChoicePinnedStatement` gives reducedness of `c.rootDatum` and
   `c.rootDatumH`, and pinned dual groups `Ĝ_c` (in `L`) and `Ĥ_c` (in `⟨L.n, D.group, hH⟩`)
   realizing `(c.dualTorus, c.rootHom)` and `(c.dualTorus, c.rootHomH)`.
2. The field `deltaIIITwo` of `IsQuasiSplitChoice` gives a value of `Δ_III₂`; unfolding
   `IsDeltaIIITwoValue` yields `IsGaloisRootPairing` for `c.rootDatum` and `c.rootDatumH`, and
   unfolding `IsDeltaIIITwoCocycle` yields `IsDualSplitting` for
   `(L.group, c.rootDatum, c.base, c.dualTorus, c.rootHom, s₀)` and
   `(D.group, c.rootDatumH, c.baseH, c.dualTorus, c.rootHomH, sH)`.
3. `simpleLifts_of_pinnedDualGroup` gives `DualTits.SimpleLifts` on both sides, and
   `isDualTitsRigid_of_simpleLifts`, with the injectivity of `c.dualTorus` from
   `IsDualSplitting`, gives `IsDualTitsRigid` on both sides.
4. On each side, the first conjunct of `IsChiEmbeddingCoherent` (multiplicativity) is
   `TransferFactor.chiEmbeddingMultiplicative` (module
   `Langlands.Endoscopy.TransferFactor.ChiEmbeddingMultiplicativeProof`) applied to these
   hypotheses, and the second (conjugacy by the dual torus) is
   `TransferFactor.chiEmbeddingConjugacy` (module
   `Langlands.Endoscopy.TransferFactor.ChiEmbeddingConjugacyProof`) applied to
   `ChiChoiceChangeStatement` and these hypotheses.

## Checks

The module compiles with no errors or warnings; `Weil.deltaIIITwoChoiceCoherenceFromPinned`
depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
