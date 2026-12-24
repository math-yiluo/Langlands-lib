# Coherence of the χ-data embeddings at admissible choices from Tits facts (Weil-type group)

Module `Langlands.Endoscopy.TransferFactor.WeilCoherenceTits`. It states two propositions in the
namespace `Langlands.Endoscopy.TransferFactor.Weil` and proves neither:
`DeltaIIITwoChoiceTitsStatement` and `DeltaIIITwoChoiceCoherenceFromTitsStatement`.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987):

- §2.1: for a based root datum with a splitting of the dual group, the Tits representatives
  `n(ω)` of Weyl group elements are well defined (they do not depend on the reduced
  decomposition), after Tits.
- §2.5: the cochain `r_p` built from χ-data depends on the choices `(λ, w_i, v₀, v₁)` only up to
  a coboundary in the dual torus.
- §2.6: the embeddings `ξ_T : ᴸT → ᴸG` attached to χ-data and a Γ-splitting are homomorphisms,
  well defined up to conjugation by `T̂`.

## Statements

Both statements have the fixed data and hypotheses of the statements of
`Langlands.Endoscopy.TransferFactor.WeilRelativeSteps`: data satisfying
`Weil.IsQuasiSplitTransferData`, points `γ_H`, `γ_G` with `γ_G` strongly regular
(`IsStronglyRegularPoint`), and admissible choices `c` for `(γ_H, γ_G)`
(`IsQuasiSplitChoice`). The choices `c` provide the root pairing `c.rootDatum` of `(G_K, T_K)`
with base `c.base`, the transported root pairing `c.rootDatumH` of `(H_K, T_H)` with base
`c.baseH`, the dual torus `c.dualTorus : T̂ → GL_n(ℂ)` and the simple root homomorphisms
`c.rootHom` (for `ᴸG = L.group`) and `c.rootHomH` (for `𝓗 = D.group`).

`DeltaIIITwoChoiceTitsStatement` asserts, at such choices, for `(L.group, c.rootDatum, c.base,
c.rootHom)` and for `(D.group, c.rootDatumH, c.baseH, c.rootHomH)`, both with the dual torus
`c.dualTorus`:

- the root pairing is reduced (`RootPairing.IsReduced`);
- `DualTits.SimpleLifts` (module `Langlands.Endoscopy.TransferFactor.DualTitsCocycle`): for each
  simple root there is exactly one simple dual Tits element, and the simple dual Tits elements
  satisfy the braid relations;
- `IsDualTitsRigid` (module `Langlands.Endoscopy.TransferFactor.ChiEmbeddingConjugacy`): two dual
  Tits elements that act alike on `c.dualTorus(T̂)` by conjugation are equal.

These are the facts of LS §2.1 for the dual group of a connected reductive group, here required
of the splittings that the choices `c` carry. The statement is an assumption to be supplied: the
Library does not derive it from `IsQuasiSplitChoice` and `Weil.IsQuasiSplitTransferData`.

`DeltaIIITwoChoiceCoherenceFromTitsStatement` is the implication

    ChiChoiceChangeStatement.{u, u, u, u, u} → DeltaIIITwoChoiceTitsStatement.{u} →
      Weil.DeltaIIITwoChoiceCoherenceStatement.{u}

where `ChiChoiceChangeStatement` (module `Langlands.Endoscopy.TransferFactor.ChiChoiceChange`)
is the change-of-choices result of LS §2.5, taken at universe `u` in all its parameters, and
`Weil.DeltaIIITwoChoiceCoherenceStatement` (module `WeilRelativeSteps`) asserts
`IsChiEmbeddingCoherent` on both sides at admissible choices: the matrix parts of the χ-data
embeddings are multiplicative, and any two are conjugate by an element of `c.dualTorus(T̂)`.

## Mathematical content

The Γ-splittings and the Galois compatibility of the root pairings are part of the `Δ_III₂` field
of `IsQuasiSplitChoice` (`IsDeltaIIITwoValue` contains `IsGaloisRootPairing` for both root
pairings and, through `IsDeltaIIITwoCocycle`, `IsDualSplitting` for both splittings). With them,
multiplicativity is `ChiEmbeddingMultiplicativeStatement` (module
`Langlands.Endoscopy.TransferFactor.ChiEmbeddingMultiplicative`), which needs `SimpleLifts` and a
reduced root pairing, and conjugacy is `ChiEmbeddingConjugacyStatement`, which needs
`ChiChoiceChangeStatement` and `IsDualTitsRigid`.
