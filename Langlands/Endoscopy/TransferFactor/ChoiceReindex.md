# Reindexing the root data of admissible choices

Module `Langlands.Endoscopy.TransferFactor.ChoiceReindex`. It imports
`Langlands.Endoscopy.TransferFactor.Relative`, `Langlands.Endoscopy.TransferFactor.ChiEmbeddingReindex`,
`Langlands.GroupScheme.Reductive.RootDatumUniquenessProof` and
`Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence`.

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278
(1987), §§3.2–3.5 and Theorem 3.7.A. In LS the roots of `T` are not labelled, so this module has
no counterpart there. In the Library a choice `c : QuasiSplitChoice F K L G H` carries root
pairings `c.rootDatum` of `(G_K, T_K)` and `c.rootDatumH` of the endoscopic roots, and two
admissible choices with the same torus `T` can label the roots differently. The module shows
that such a choice can be moved to the labelling of another choice without changing its
admissibility (`IsQuasiSplitChoice`) or its `Δ_0` (`deltaZero`).

## `exists_rootDatum_reindex`

Hypotheses: `G` is connected reductive (`IsConnectedReductive G`), `c` is admissible
(`IsQuasiSplitChoice … γH γG c`), and `P'` is a root pairing on the character and cocharacter
lattices of `T_K` with `IsRootDatumOf (G_K → T_K) P'`. Conclusion: there is a bijection
`π` of the roots of `c` with `P'.toLinearMap = c.rootDatum.toLinearMap`,
`P'.root (π i) = c.rootDatum.root i` and `P'.coroot (π i) = c.rootDatum.coroot i`.

Proof. `T_K` is a maximal torus of `G_K` (`maximalTorusBaseChange`) and is split, since `K` is a
separable closure of `F` (`AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure`).
`G_K` is connected reductive (`GaloisPinningData.isConnectedReductive` of `dG`). Since both
`c.rootDatum` (by the field `rootDatum` of `IsQuasiSplitChoice`) and `P'` are root data of
`(G_K, T_K)`, the uniqueness theorem `rootDatumUniqueness` (Milne, *Algebraic Groups*, Theorem
21.11) gives `π` matching roots and coroots. The pairings agree because `IsRootDatumOf` fixes
the pairing to be the canonical pairing of characters with cocharacters.

## `exists_reindexed_choice`

Hypotheses: `G` is connected reductive; `c` is admissible; and the choice `c'` obtained from `c`
by replacing `s_T`, the root data with their bases (`rootDatum`, `base`, `rootDatumH`, `baseH`),
the embedding `dualTorus : T̂ → Ĝ` and the simple root homomorphisms (`rootHom`, `rootHomH`) is
admissible. Conclusion: there are bases `base₂` of `c.rootDatum` and `baseH₂` of `c.rootDatumH`
and simple root homomorphisms `rootHom₂`, `rootHomH₂` such that the choice `c''` with the root
data `c.rootDatum`, `c.rootDatumH` of `c`, and with `sT`, `base₂`, `baseH₂`, `dualTorus`,
`rootHom₂`, `rootHomH₂`, is admissible and `deltaZero c'' = deltaZero c'`.

Proof.

* `exists_rootDatum_reindex` applied to `P' = c'.rootDatum` gives `π`.
* The root data of `H` of `c` and `c'` are root subpairings of `c.rootDatum` and `c'.rootDatum`
  (field `rootSubpairing`) with the same set of roots: by the field `rootsH`, both sets equal
  `rootFinsetFrom K c.inclusion c.inclusionH c.embedding`, which only depends on fields shared by
  `c` and `c'`.
  `exists_subpairing_reindex` gives `πH`.
* `exists_base_reindex` transports `base` and `baseH` to bases `base₂`, `baseH₂` of `c.rootDatum`
  and `c.rootDatumH` with support `π⁻¹(base.support)` and `πH⁻¹(baseH.support)`.
* `rootHom₂ := rootHom ∘ π` and `rootHomH₂ := rootHomH ∘ πH`.
* Admissibility of `c''`: every field of `IsQuasiSplitChoice` except four is a field of
  `c'` that does not mention the root data, so it is taken from `c'`. The fields `rootDatum`,
  `rootSubpairing` and `rootsH` are those of `c`, since `c''` has the root data of `c`. The field
  `deltaIIITwo` (existence of a `Δ_III₂` value) is transported from `c'` by
  `isDeltaIIITwoValue_reindex_iff`.
* `Δ_0`: `deltaZero` is the product of `Δ_I`, `Δ_II`, `Δ_III₁`, `Δ_III₂` and `Δ_IV`. Only the
  factor `Δ_III₂` sees the root data, and `deltaIIITwo_reindex` shows it is the same for `c''`
  and `c'`. The other factors agree by definition.
