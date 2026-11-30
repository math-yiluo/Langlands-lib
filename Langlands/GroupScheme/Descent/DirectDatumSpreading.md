# Descent data on pulled-back groups spread out from cofiltered affine limits

The module `Langlands.GroupScheme.Descent.DirectDatumSpreading` (namespace
`Langlands.GroupScheme.Descent.DirectDatum`) shows that a Čech descent datum on a group
scheme pulled back to the limit of a cofiltered diagram of affine schemes is, at some level,
the restriction of a descent datum at that level (`exists_level_datum`). This is the limit
argument with which Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §6.5, proof of
Theorem 1, printed p. 160 (PDF p. 167; literature ID
`bosch-lutkebohmert-raynaud-1990-neron-models`), replace a field extension `K'` of `K` by a
finitely generated `K`-subalgebra; the module proves it for any cofiltered affine diagram over
an affine base. Data, solutions, `Overlap`, `Triple`, `p1`–`p3`, `p12`, `p23`, `p13`,
`pullHom`, `pullIso` and `pullbackComparison` are those of
`Langlands.GroupScheme.Descent.Data`; `reindexHom` and `reindexIso` are those of
`Langlands.GroupScheme.Descent.Reindex`.

## Direct data (section `Direct`)

Let `ρ : Y ⟶ B`, `τ : Y ⟶ Z` and `𝒢` a group scheme over `Z`. A datum along `ρ` on the
pulled-back group `(baseChange τ).obj 𝒢` has an overlap isomorphism between iterated
pullbacks of `𝒢`; it is more convenient to use direct pullbacks along the composites
`fst ρ ≫ τ` and `snd ρ ≫ τ`.

- `cocycleLeft ρ τ ε` is the pullback of `ε` along `p12` followed by its pullback along
  `p23`, and `cocycleRight ρ τ ε` its pullback along `p13`; `DirectCocycle ρ τ ε` is their
  equality.
- `cocycle_reindexIso_iff`: the overlap `reindexIso τ (fst ρ) (snd ρ) ε` satisfies the
  cocycle condition of `Datum` if and only if `ε` satisfies `DirectCocycle`; this uses
  `pullHom_reindexHom`, `reindexHom_comp` and the injectivity of `reindexHom`
  (`reindexHom_injective`).
- `directDatum ρ τ ε h` is the datum with overlap `reindexIso τ (fst ρ) (snd ρ) ε`.
  Conversely `directOverlap ρ τ E` is the overlap of a datum `E` conjugated by the
  comparisons `pullbackComparison`, it satisfies `DirectCocycle`
  (`directCocycle_directOverlap`), and `directDatum_directOverlap` recovers `E`.

## Transfer along maps of overlaps (section `Transfer`)

For a map `q : Overlap ρ' ⟶ Overlap ρ` and a map `r : Triple ρ' ⟶ Triple ρ` commuting with
`p12` and `p23`, the map `r` also commutes with `p13` (`tripleMap_p13`), and pulling back the
two sides of the direct cocycle condition along `r` gives the two sides for the pulled-back
overlap (`pullHom_cocycleLeft`, `pullHom_cocycleRight`, by `pullHom_comp` and
`pullHom_pullHom` from `Langlands.GroupScheme.Descent.PullHomCoherence`).

## Restriction of a direct datum (section `Compatibility`)

`compatible_reindex_directDatum`: for a commutative square `q ≫ ρ = t ≫ b` with
`t : V ⟶ C`, `q : V ⟶ Y`, `b : C ⟶ B`, and `τ'' = q ≫ τ`, a datum `F` along `t` on
`(baseChange τ'').obj 𝒢` whose overlap is the reindexed pullback of `ε` along the canonical
map `Overlap t ⟶ Overlap ρ` is compatible, through the comparison
`pullbackComparison τ q τ'' _ 𝒢`, with the restriction `(directDatum ρ τ ε h).reindex t q b w`
(`Datum.reindex` from `Langlands.GroupScheme.Descent.Refinement`). The two homomorphisms are
compared through their projections to `𝒢` (`LimitSpreading.core_pullHom`) after
`hom_ext_pullback_tower`.

## Spreading out a datum (section `Spreading`)

`exists_level_datum`: let `I` be cofiltered, `Y : I ⥤ Scheme` a diagram of affine schemes
with a limit cone `c`, `B` an affine scheme, `ρ : Y ⟶ const B` and `τ : Y ⟶ const Z`, and
`p : c.pt ⟶ B`, `lam : c.pt ⟶ Z` with `c.π.app i ≫ ρ.app i = p` and
`c.π.app i ≫ τ.app i = lam` for all `i`. Let `𝒢` be a group scheme over `Z` which is
quasi-compact, quasi-separated and locally of finite presentation over `Z`. Then for every
datum `E : Datum p ((baseChange lam).obj 𝒢)` there are a level `j` and a datum
`Ej : Datum (ρ.app j) ((baseChange (τ.app j)).obj 𝒢)` such that the restriction
`Ej.reindex p (c.π.app j) (𝟙 B) _` is compatible with `E` through
`pullbackComparison (τ.app j) (c.π.app j) lam _ 𝒢`.

Proof as implemented:

1. The overlaps `O = levelPullback ρ ρ` of the levels form a cofiltered diagram of affine
   schemes whose limit is the overlap `Overlap p` of the limit, and the triple overlaps
   `T = levelPullback (levelPullbackSnd ρ ρ) (levelPullbackFst ρ ρ)` have limit `Triple p`
   (`LimitSpreading.levelPullbackConeIsLimit`, with the constant diagram on `B` and its
   limit `isLimitConstCone`).
2. The direct overlap of `E` is an isomorphism between the pullbacks of `𝒢` along
   `fst p ≫ lam` and `snd p ≫ lam`; `LimitSpreading.exists_level_liftIso` gives an
   isomorphism `A` at a level `i` of `O` pulling back to it.
3. Pulled back to `Triple p`, the two sides of the direct cocycle condition for `A` become
   those of the direct overlap of `E` (`pullHom_cocycleLeft`, `pullHom_cocycleRight`), which
   agree (`directCocycle_directOverlap`). By `LimitSpreading.exists_level_eq` on the diagram
   `T` they agree after pulling back along a transition map `T.map f` with `f : j ⟶ i`, so the
   pullback `εj` of `A` along `O.map f` satisfies `DirectCocycle` at level `j`.
4. `Ej = directDatum (ρ.app j) (τ.app j) εj _`. The pullback of `εj` along the canonical map
   `Overlap p ⟶ Overlap (ρ.app j)` is the direct overlap of `E`, so
   `compatible_reindex_directDatum` gives the compatibility.
