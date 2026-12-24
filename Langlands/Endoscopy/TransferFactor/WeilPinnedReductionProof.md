# Proof of the pinned realizations of the splittings of admissible choices from repinning

Module `Langlands.Endoscopy.TransferFactor.WeilPinnedReductionProof`. It proves
`Weil.DeltaIIITwoChoicePinnedFromRepinStatement` (module
`Langlands.Endoscopy.TransferFactor.WeilPinnedReduction`) as the theorem
`Langlands.Endoscopy.TransferFactor.Weil.deltaIIITwoChoicePinnedFromRepin`, and defines nothing
else.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
§1.3 (the admissible embedding identifies the dual tori and root data) and §2.6 (the
Γ-splittings of `Ĝ` and `Ĥ` used by the χ-data embeddings).

## Proof

Assume `Cover.PinnedDualGroup.RepinStatement` (module
`Langlands.Endoscopy.Cover.PinnedDualGroupRepin`) and `Weil.DeltaIIITwoChoiceRootDatumStatement`.
Fix the data of `Weil.IsQuasiSplitTransferData`, a strongly regular `γ_G` and admissible
choices `c`.

1. `DeltaIIITwoChoiceRootDatumStatement` gives equivalences of root pairings
   `e_G : dG.rootDatum.flip ≃ c.rootDatum.flip` and `e_H : dH.rootDatum.flip ≃
   c.rootDatumH.flip` with `c.dualTorus t = jH(t ∘ e_G ∘ ℓ)` and `c.dualTorus t = jH(t ∘ e_H)`
   for every `t`.
2. The field `dualG` of the data gives a pinned dual group `Ĝ` of the pinning `dG`, realized in
   `L`, with torus embedding `jG = Ĝ.torusEmbedding` and `IsCompatibleDualTori dG dH jG jH ℓ`.
   Its clause `torus` says `jH(t ∘ ℓ) = jG(t)`. Applied to `t ∘ e_G`, it turns the first identity
   of step 1 into `c.dualTorus t = Ĝ.torusEmbedding(t ∘ e_G)`.
3. The field `dualH` gives the connectedness `hH` of the fibre of `D.group` over `1` and a pinned
   dual group `Ĥ` of the pinning `dH`, realized in the matrix L-group `⟨L.n, D.group, hH⟩`, with
   `jH = Ĥ.torusEmbedding`. The second identity of step 1 becomes
   `c.dualTorus t = Ĥ.torusEmbedding(t ∘ e_H)`.
4. The `Δ_III₂` field of `IsQuasiSplitChoice` gives `IsDualSplitting` for
   `(c.base, c.dualTorus, c.rootHom)` in `L.group` and for `(c.baseH, c.dualTorus, c.rootHomH)` in
   `D.group`. Its clauses `root_hom` and `root_injective` say that on the simple roots the maps
   `c.rootHom i` and `c.rootHomH i` are injective root homomorphisms for `c.dualTorus` and the
   corresponding coroots.
5. `RepinStatement`, applied to `Ĝ`, `e_G`, `c.dualTorus` and `c.rootHom`, gives that
   `c.rootDatum` is reduced and a pinned dual group of `(c.rootDatum, c.base)` realized in `L`
   with torus embedding `c.dualTorus` and simple root embeddings `c.rootHom`. Applied to `Ĥ`,
   `e_H`, `c.dualTorus` and `c.rootHomH`, it gives the same for `(c.rootDatumH, c.baseH)` in
   `⟨L.n, D.group, hH⟩`. With the connectedness `hH` of step 3, these are the conclusions of
   `Weil.DeltaIIITwoChoicePinnedStatement`.

The tori `PinnedDualTorus dG` and `SplitDual F K dG.torus` agree by definition, and the proof
passes between them by `rfl`.
