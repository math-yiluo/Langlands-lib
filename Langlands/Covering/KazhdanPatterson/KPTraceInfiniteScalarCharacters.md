# Place characters on scalar lifts at the infinite places

This module records how the local central characters of a Kazhdan–Patterson trace datum
`C : KPTraceCoverData hζ (r+1) c` behave on the scalar elements of the local covers at the
infinite places. It is a bookkeeping lemma about the characters fixed in
`Langlands.Covering.KazhdanPatterson.KPTraceSourceCharacters`; no new mathematics enters.

## Declarations

* `kpInfiniteScalarLift C v a` (an abbreviation): for an infinite place `v` and a unit
  `a` of the completion `K_v`, the element of the local cover
  `(C.datum.localCocycle (.inr v)).Extension` obtained by transporting
  `scalarPowerLift … n a` (the section value at the scalar matrix `a^n · 1` for the local
  Bruhat cocycle) back along the inverse of the local Bruhat equivalence
  `kpNumberFieldLocalBruhatEquiv`.
* `kpScalarPowerAtPlace_infinite`: by definition, the global element
  `kpScalarPowerAtPlace … (.inr v) a` is the image of `kpInfiniteScalarLift C v a` under the
  local embedding `C.datum.localEmbedding (.inr v)` into the global cover. The proof is `rfl`.
* `PlaceCharacters.infiniteScalarLift`: let `χ` be an idele class character and `Ω` a
  character of the centre of the global cover that are compatible in the sense of
  `IsKPCompatibleCentralCharacter`, and let `ξ`, `η` be the local central characters of the
  linear groups and of the local covers attached to them by `PlaceCharacters`. Then for each
  infinite place `v` and each `a ∈ K_v^×` the lift `kpInfiniteScalarLift C v a` is central in
  the local cover, and
  `η v (kpInfiniteScalarLift C v a) = ξ v (a · 1)`,
  where `a · 1` is the scalar matrix, read in the centre of `GL_{r+1}(K_v)` through
  `scalarCenterContinuousEquiv`.

In words: on the scalar lifts at an infinite place, the character of the cover and the
character of the linear group agree, both being the value `χ(ι_v a)` of the idele class
character at the idele that is `a` at `v` and `1` elsewhere. This is the archimedean instance
of the relation between the central characters on the two sides that the compatibility
condition `IsKPCompatibleCentralCharacter` imposes on the lifts of `n`-th powers of scalars
(compare Kazhdan–Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), where the
centre of the cover is described through such lifts).

## Proof

The last clause of `IsKPCompatibleCentralCharacter` gives, for each place and each unit
`a`, that `kpScalarPowerAtPlace … (.inr v) a` is central in the global cover and that `Ω`
takes the value `χ(ι_v a)` there. `PlaceCharacters` states that `ξ v (a · 1) = χ(ι_v a)` and
that `η v z = Ω (single z)`, where `single` embeds the centre of the local cover into the
centre of the global cover; its underlying element is the local embedding
(`kpTrace_single_val`).

Centrality of the local lift is deduced from the centrality of its image: the local
embedding is an injective homomorphism (`localEmbedding_injective`), so the identity
`ι(x y) = ι(y x)` in the global cover gives `x y = y x` in the local cover. With the
centrality established, the two descriptions of `η v` and `ξ v` combine with the
compatibility clause to give the stated equality.
