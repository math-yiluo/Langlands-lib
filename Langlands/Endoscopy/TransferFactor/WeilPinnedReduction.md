# Pinned realizations of the splittings of admissible choices from root-datum comparisons (Weil-type group)

Module `Langlands.Endoscopy.TransferFactor.WeilPinnedReduction`. It states two propositions in
the namespace `Langlands.Endoscopy.TransferFactor.Weil` and proves neither:
`DeltaIIITwoChoiceRootDatumStatement` and `DeltaIIITwoChoicePinnedFromRepinStatement`.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987):

- §1.3: an admissible embedding `T_H → T` and the choice of Borel subgroups identify the root
  datum of `(G, T)` with that of the pinned torus of `G`, the root datum of `(H, T_H)` with that
  of the pinned torus of `H`, and `T̂` with the torus of the splittings of `Ĝ` and `Ĥ`.
- §2.6: the χ-data embeddings are built from Γ-splittings of `Ĝ` and of `Ĥ` with torus `T̂`.

## Statements

Both statements have the fixed data and hypotheses of `Weil.DeltaIIITwoChoicePinnedStatement`
(module `Langlands.Endoscopy.TransferFactor.WeilCoherencePinned`): data satisfying
`Weil.IsQuasiSplitTransferData`, points `γ_H`, `γ_G` with `γ_G` strongly regular
(`IsStronglyRegularPoint`), and admissible choices `c` for `(γ_H, γ_G)` (`IsQuasiSplitChoice`).
Among the data are the Galois pinnings `dG` of `G` and `dH` of `H`, the lattice map
`ℓ : X_*(T̄_H) → X_*(T̄)` between the cocharacters of their pinned tori, and the torus embedding
`jH : Hom(X_*(T̄_H), ℂ^×) → GL_n(ℂ)` of the pinned dual group `Ĥ`. The choices provide the root
pairings `c.rootDatum` of `(G_K, T_K)` and `c.rootDatumH` (the roots of `T_H` in `H`, transported
to `T`), and the dual torus `c.dualTorus : T̂ = Hom(X_*(T_K), ℂ^×) → GL_n(ℂ)`.

`DeltaIIITwoChoiceRootDatumStatement` asserts, at such choices:

- there is an equivalence of root pairings `e_G : dG.rootDatum.flip ≃ c.rootDatum.flip` with
  `c.dualTorus t = jH (t ∘ e_G ∘ ℓ)` for all `t ∈ T̂`;
- there is an equivalence of root pairings `e_H : dH.rootDatum.flip ≃ c.rootDatumH.flip` with
  `c.dualTorus t = jH (t ∘ e_H)` for all `t ∈ T̂`.

Here `dG.rootDatum` is the root datum `dG.toSplitPinning.rootDatum` of the pinning, and `t ∘ e`
means precomposition with the weight map of `e`, a lattice isomorphism between the cocharacter
lattices. The statement is an assumption to be supplied: the Library does not derive it from
`IsQuasiSplitChoice` and `Weil.IsQuasiSplitTransferData`.

`DeltaIIITwoChoicePinnedFromRepinStatement` is the implication

    Cover.PinnedDualGroup.RepinStatement.{u, u, u} → DeltaIIITwoChoiceRootDatumStatement.{u} →
      DeltaIIITwoChoicePinnedStatement.{u}

where `Cover.PinnedDualGroup.RepinStatement` (module
`Langlands.Endoscopy.Cover.PinnedDualGroupRepin`) says that a splitting of `L.dual` with the
torus of a pinned dual group, read through an equivalence of flipped root pairings, and with
injective abstract root homomorphisms for the simple coroots, is the splitting of a pinned dual
group whose root pairing is reduced.

## Mathematical content

On the side of `H`, `IsQuasiSplitChoice.dualTorus_eq` writes `c.dualTorus t` as `jH (t ∘ τ)`,
where `τ` transports cocharacters of the pinned torus of `H` to `T` along a conjugating
isomorphism and the admissible embedding. The transport carries the coroots of `dH` to the
coroots of `c.rootDatumH` (compare `transported_coroots` in the module
`Langlands.Endoscopy.TransferFactor.EndoscopicCentralizerReductionProof`), so it is the weight
map of `e_H`.

On the side of `G`, `IsAdmissibleEmbedding` relates `ℓ` to a conjugating isomorphism of the pinned
torus of `G` onto `T_K`, and that isomorphism identifies `dG.rootDatum` with `c.rootDatum`. The
conjugating isomorphism for `H` that it uses may differ from the one in `dualTorus_eq` by an
element of the Weyl group of `H`. This element acts on the cocharacters of `T` through the Weyl
group of `G`, so `e_G` is that identification composed with a Weyl element.

Given the statement, `DeltaIIITwoChoicePinnedFromRepinStatement` follows by applying
`RepinStatement` to the pinned dual groups `Ĝ` and `Ĥ` of the fields `dualG` and `dualH` of the
data. `IsCompatibleDualTori` (`jH (s ∘ ℓ) = jG s`) turns `jH (t ∘ e_G ∘ ℓ)` into
`Ĝ.torusEmbedding (t ∘ e_G)`. The root homomorphisms are those of the dual splittings
(`IsDualSplitting`) in the `Δ_III₂` field of `IsQuasiSplitChoice`.
