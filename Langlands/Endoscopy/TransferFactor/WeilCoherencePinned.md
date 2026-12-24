# Coherence of the χ-data embeddings at admissible choices from pinned dual groups (Weil-type group)

Module `Langlands.Endoscopy.TransferFactor.WeilCoherencePinned`. It states two propositions in
the namespace `Langlands.Endoscopy.TransferFactor.Weil` and proves neither:
`DeltaIIITwoChoicePinnedStatement` and `DeltaIIITwoChoiceCoherenceFromPinnedStatement`.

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

`DeltaIIITwoChoicePinnedStatement` asserts, at such choices:

- `c.rootDatum` is reduced (`RootPairing.IsReduced`), and there is a pinned complex dual group
  `Ĝ_c : Cover.PinnedDualGroup c.rootDatum c.base L.toMatrixLGroup` (module
  `Langlands.Endoscopy.Cover.PinnedDualGroup`) whose torus embedding `Ĝ_c.torusEmbedding` is
  `c.dualTorus` and whose simple root homomorphisms `Ĝ_c.rootEmbedding i` equal `c.rootHom i` for
  every `i` in the support of `c.base`;
- `c.rootDatumH` is reduced, the fibre of `D.group` over `1 ∈ W` is connected (the proof `hH` of
  this makes `⟨L.n, D.group, hH⟩` a `Generic.MatrixLGroup`), and there is a pinned complex dual
  group `Ĥ_c : Cover.PinnedDualGroup c.rootDatumH c.baseH ⟨L.n, D.group, hH⟩` whose torus
  embedding is `c.dualTorus` and whose simple root homomorphisms equal `c.rootHomH i` for every
  `i` in the support of `c.baseH`.

A `Cover.PinnedDualGroup P b L` is a connected reductive group scheme over `ℂ` with a split
pinning, a faithful matrix representation whose complex points form the dual group `L.dual`, and
an isomorphism of its root datum onto the dual of `P` matching the simple roots with `b`. So the
statement says that the Γ-splitting carried by `c` on each side is the splitting attached to a
pinning of the complex dual group. It is an assumption to be supplied: the Library does not
derive it from `IsQuasiSplitChoice` and `Weil.IsQuasiSplitTransferData`.

`DeltaIIITwoChoiceCoherenceFromPinnedStatement` is the implication

    ChiChoiceChangeStatement.{u, u, u, u, u} →
      Cover.PinnedDualGroup.SimpleTitsExistsStatement.{u, u, u} →
      Cover.PinnedDualGroup.SimpleTitsUniqueStatement.{u, u, u} →
      Cover.PinnedDualGroup.BraidStatement.{u, u, u} →
      DeltaIIITwoChoicePinnedStatement.{u} → Weil.DeltaIIITwoChoiceCoherenceStatement.{u}

where

- `ChiChoiceChangeStatement` (module `Langlands.Endoscopy.TransferFactor.ChiChoiceChange`) is the
  change-of-choices result of LS §2.5, taken at universe `u` in all its parameters;
- the three statements of `Cover.PinnedDualGroup` (taken at universe `u` in all their parameters)
  assert, for every pinned dual group realized in a matrix L-group, that each simple coroot has a
  simple dual Tits element (`IsDualSimpleTitsElement`), that it is unique, and that the simple
  dual Tits elements satisfy the braid relations;
- `Weil.DeltaIIITwoChoiceCoherenceStatement` (module `WeilRelativeSteps`) asserts
  `IsChiEmbeddingCoherent` on both sides at admissible choices: the matrix parts of the χ-data
  embeddings are multiplicative, and any two are conjugate by an element of `c.dualTorus(T̂)`.

## Mathematical content

The Γ-splittings and the Galois compatibility of the root pairings are part of the `Δ_III₂` field
of `IsQuasiSplitChoice` (`IsDeltaIIITwoValue` contains `IsGaloisRootPairing` for both root
pairings and, through `IsDeltaIIITwoCocycle`, `IsDualSplitting` for both splittings). With them,
multiplicativity is `ChiEmbeddingMultiplicativeStatement` (module
`Langlands.Endoscopy.TransferFactor.ChiEmbeddingMultiplicative`), which needs
`DualTits.SimpleLifts` (module `Langlands.Endoscopy.TransferFactor.DualTitsCocycle`) and a
reduced root pairing, and conjugacy is `ChiEmbeddingConjugacyStatement` (module
`Langlands.Endoscopy.TransferFactor.ChiEmbeddingConjugacy`), which needs
`ChiChoiceChangeStatement` and the rigidity `IsDualTitsRigid`. The three Tits statements give
`DualTits.SimpleLifts` for the splitting of a pinned dual group; rigidity follows from
`DualTits.SimpleLifts` because the torus embedding is injective. The pinned statement supplies
the pinned dual groups and reducedness.

## Why the pinned statement is expected to hold

This explains the mathematics; none of it is proved in the Library.

For genuine L-group data, `L.dual` is the group of complex points of a connected reductive group
`Ĝ` over `ℂ` with a faithful representation, and `IsQuasiSplitChoice.dualTorus_eq` writes
`c.dualTorus` as `jH` composed with the transport of the dual torus, so its image is a maximal
torus of `Ĝ`. `IsDualSplitting` (from the `Δ_III₂` value) makes the `c.rootHom i` nontrivial root
homomorphisms for the simple coroots of `c.base`, and their equivariance under the torus forces
them to be the complex points of root homomorphisms of `Ĝ`. The torus, the Borel subgroup
determined by `c.base` and the root homomorphisms `c.rootHom i` of the simple coroots then form
a pinning of `Ĝ`; the duality between the characters of this torus and `Y` that underlies
`c.dualTorus` identifies the root datum of `Ĝ` with the dual of `c.rootDatum`, and these data
give `Ĝ_c`. The same
argument applies to `Ĥ`, the identity component of `D.group` over `1`. Reducedness holds because
`c.rootDatum` and `c.rootDatumH` are root data of split connected reductive groups
(`Langlands.GroupScheme.RootPairNoncommutation.isReduced`).
