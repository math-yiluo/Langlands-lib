# Reindexing the root pairing of χ-data embeddings and of `Δ_III₂`

Module `Langlands.Endoscopy.TransferFactor.ChiEmbeddingReindex`. It imports
`Langlands.Endoscopy.TransferFactor.DeltaIIITwo` and proves that the predicates of
`Langlands.Endoscopy.TransferFactor.ChiEmbedding` and `Langlands.Endoscopy.TransferFactor.DeltaIIITwo`,
and the value `deltaIIITwo`, do not change when a root pairing is replaced by a reindexed copy.

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278
(1987), §§2.1, 2.5, 2.6 and 3.5. The root datum of a maximal torus is determined up to the
labelling of its roots (Milne, *Algebraic Groups*, Theorem 21.11; in the Library
`RootDatumUniquenessStatement`), and the constructions of LS only use roots, coroots, the
pairing and the simple roots. The module makes this precise for the Library's definitions; it
has no counterpart in LS, where roots are not labelled.

## Setting

`P : RootPairing ι ℤ X Y` and `P' : RootPairing ι' ℤ X Y` are root pairings on the same lattices,
and `π : ι ≃ ι'` is a bijection with

* `hpair : P'.toLinearMap = P.toLinearMap` (the same pairing of `X` with `Y`),
* `hroot : ∀ i, P'.root (π i) = P.root i` and `hcoroot : ∀ i, P'.coroot (π i) = P.coroot i`.

Bases `b : P.Base`, `b' : P'.Base` correspond when `hb : ∀ i, i ∈ b.support ↔ π i ∈ b'.support`.
Simple root homomorphisms `x : ι → …` and `x' : ι' → …` correspond when
`hx : ∀ i ∈ b.support, x' (π i) = x i`.

## The root pairing

* `reflection_reindex`, `coreflection_reindex`: `P'.reflection (π i) = P.reflection i` and
  `P'.coreflection (π i) = P.coreflection i`, from the formulas
  `x ↦ x - ⟨x, α_i^∨⟩ α_i` and `y ↦ y - ⟨α_i, y⟩ α_i^∨`.
* `range_coroot_reindex`, `pairingRootFinset_reindex`: the two pairings have the same coroots and
  the same finite set of roots.
* `basePositive_reindex`: corresponding bases give the same gauge `basePositive` on the roots,
  since the coroots of their simple indices are the same elements of `Y`.
* `exists_base_reindex`: every base `b'` of `P'` has a corresponding base of `P`, with support
  `π⁻¹(b'.support)`. Each field of `RootPairing.Base` is transported along `P.root ∘ π⁻¹ = P'.root`
  and `P.coroot ∘ π⁻¹ = P'.coroot`.

## Words in the Weyl group

The Weyl groups `P.weylGroup` and `P'.weylGroup` are different subgroups of different
automorphism groups, so words are compared through the injective homomorphism
`RootPairing.Equiv.weightHom` to the automorphisms of `X`.

* `weightHom_list_prod_ofIdx`: a word `s_{i_1} ⋯ s_{i_r}` maps to
  `P.reflection i_1 ⋯ P.reflection i_r`.
* `weylGroup_eq_iff_weightHom`: two elements of `P.weylGroup` are equal exactly when their images
  are (`RootPairing.Equiv.weightHom_injective`).
* `weightHom_list_prod_reindex`: a word in the reflections of `P` and the word in the reflections
  of `P'` with indices moved by `π` have the same image.
* `list_coe_subtype_eq_map`: the coercion of a list of elements of a subtype is the list of their
  values. `IsDualTitsElement` states its conditions on the coercion of a list of simple indices.

## Dual Tits elements, Γ-splittings and χ-data embeddings

For a matrix model `grp` of an L-group:

* `IsDualSimpleTitsElement.reindex`: the simple Tits element of `α_i^∨` for `(P, x)` is the simple
  Tits element of `α_{π i}^∨` for `(P', x')`. Its definition only uses `P.coroot i`,
  `P.coreflection i` and `x i`.
* `IsDualTitsElement.reindex`: if `m` is the Tits representative of `ω ∈ P.weylGroup` for a reduced
  word `l` in `b.support`, then `m` is the Tits representative, for `(P', b', x')`, of the element
  `ω'` of `P'.weylGroup` given by the word `π(l)`. The word `π(l)` is reduced: a shorter word
  `l''` for `ω'` would give the word `π⁻¹(l'')` for `ω` (compare images under `weightHom`), against
  the minimality of `l`.
* `IsDualSplitting.reindex`: a Γ-splitting for `(P, b, x)` is one for `(P', b', x')`. Its roots
  are the same coroots, and its simple root homomorphisms are the same maps.
* `IsGaloisWeylTwist.reindex`: the Galois Weyl twist `ω_T(σ)` with representative `m` transports
  to some `ω'` with the same representative `m`. Its second condition does not involve `P`.
* `IsChiEmbedding.reindex`: a χ-data embedding for `(P, b, x)` is one for `(P', b', x')`, with the
  same matrix part. The χ-data, the choices of LS §2.5 and the cochain `r_p` are the same, since
  the set of roots, the gauge `basePositive` and the pairing are unchanged.

## `Δ_III₂`

* `IsGaloisRootPairing.reindex`, `IsRootSubpairing.reindex`: the Galois compatibility of a root
  pairing, and the relation between the root pairings of `G` and `H`, are unchanged (for
  `IsRootSubpairing`, both pairings are reindexed, along `π` and `πH`).
* `exists_subpairing_reindex`: if `PH ⊆ P` and `PH' ⊆ P'` are root subpairings
  (`IsRootSubpairing`) with the same set of roots `Set.range PH'.root = Set.range PH.root`, and
  `P'` is `P` reindexed along `π`, then there is `πH : ιH ≃ ιH'` with the same pairing,
  `PH'.root (πH i) = PH.root i` and `PH'.coroot (πH i) = PH.coroot i`. The bijection `πH` matches
  the indices with the same root; its coroots agree because each coroot of `PH` (resp. `PH'`) is
  the coroot of the same root in `P` (resp. `P'`), and those agree by `hcoroot`.
* `IsDeltaIIITwoCocycle.reindex`, `IsDeltaIIITwoValue.reindex`: the cocycle `a` of LS §3.5 and
  the value `Δ_III₂ = ⟨a, γ⟩` are unchanged when the root pairings `P` of `G` and `PH` of `H` are
  both reindexed, with corresponding bases and simple root homomorphisms.
* `isDeltaIIITwoValue_reindex_iff`: the converse also holds, by applying
  `IsDeltaIIITwoValue.reindex` to the inverse bijections.
* `deltaIIITwo_reindex`: `deltaIIITwo` takes the same value for the two sets of data. The two
  predicates `IsDeltaIIITwoValue … ` (as functions of the value) are equal, so the definitions of
  `deltaIIITwo` agree term by term.
