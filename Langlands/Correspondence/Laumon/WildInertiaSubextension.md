# Wild inertia and finite-level lower groups of a finite subextension

Module `Langlands.Correspondence.Laumon.WildInertiaSubextension`.

Let `K₁ / K` be a finite extension of nonarchimedean local fields of either characteristic
inside a common separable closure `Ω`. Restriction of scalars
(`AlgEquiv.restrictScalarsHom K`) makes `Gal(Ω/K₁)` a subgroup of `Gal(Ω/K)`. This module shows
that the wild inertia group of `K₁` is the wild inertia group of `K` intersected with
`Gal(Ω/K₁)`, and the same for the finite-level subgroups `P_j` of wild inertia of
`Langlands.Correspondence.Laumon.SlopesFiniteLevel`.

## Setting

The fields carry the hypotheses of the section `Finite` of
`Langlands.LocalFactor.Ramification.Herbrand.UnramifiedExtension`, without its unramifiedness
hypothesis: `K` and `K₁` are nonarchimedean local fields with `[Algebra K K₁]`,
`[ValuativeExtension K K₁]` (the valuation of `K₁` restricts to that of `K`), `Ω` is a separable
closure of both with `IsScalarTower K K₁ Ω`, and for the statements on wild inertia
`[FiniteDimensional K K₁]`. For a finite Galois subextension `M` of `Ω/K` containing `K₁`
(`h : ∀ x : K₁, algebraMap K₁ Ω x ∈ M`), `extendFiniteGalois h` is `M` viewed over `K₁`; the lower
groups of `M/K` are computed in `localTopologicalData K M` and those of `M/K₁` in
`localTopologicalData K₁ (extendFiniteGalois h)`, each field with its own realization.

## Statements

In `Langlands.Ramification.Local`:

- `absoluteFiniteRestriction_mem_map_of_le`: for any field `F`, finite Galois levels `N ≤ M` of
  `Ω/F` and a subgroup `P` of `Gal(Ω/F)`, if the restriction of `σ` to `M` lies in the image of
  `P`, so does its restriction to `N`.
- `absoluteFiniteRestriction_restrictScalars_mem_lowerRamificationGroup_iff`: for `τ ∈ Gal(Ω/K₁)`
  and `i : ℕ`, the restriction of `τ` (viewed over `K`) to `M` lies in the lower group
  `G_i(M/K)` exactly when the restriction of `τ` to `extendFiniteGalois h` lies in `G_i(M/K₁)`;
  `absoluteFiniteRestriction_restrictScalars_mem_lowerRamificationGroupInt_iff` is the same for
  integer indices.
- `map_localWildInertia_eq_lowerRamificationGroup_one`: restriction to a finite Galois level `L`
  carries wild inertia onto the first lower group `G_1(L/K)`.
- `restrictScalars_mem_localWildInertia_iff`: `τ ∈ Gal(Ω/K₁)` lies in `localWildInertia K₁ Ω`
  if and only if `τ.restrictScalars K` lies in `localWildInertia K Ω`;
  `comap_restrictScalarsHom_localWildInertia` states `P_K ∩ Gal(Ω/K₁) = P_{K₁}` as an equality of
  subgroups of `Gal(Ω/K₁)`.

In `Langlands.Henniart.Laumon`:

- `finiteLevelLowerGroup_normal` (instance): `P_j = P ∩ res_L⁻¹ (G_j)` is normal in `Gal(Ω/K)`.
- `comap_restrictScalarsHom_finiteLevelLowerGroup`: for a level `M ⊇ K₁` and `j : ℤ`, the
  preimage of `finiteLevelLowerGroup K Ω M j` in `Gal(Ω/K₁)` is
  `finiteLevelLowerGroup K₁ Ω (extendFiniteGalois h) j`.

## Proofs

- `absoluteFiniteRestriction_mem_map_of_le`: if `σ` and `τ ∈ P` agree on `M`, they agree on
  `N ⊆ M` (`absoluteFiniteRestriction_apply_coe`).
- Lower groups: `levelRestriction_absoluteFiniteRestriction` (module `UnramifiedExtension`)
  writes the restriction of `τ.restrictScalars K` to `M` as `levelRestriction h` of the
  restriction of `τ` to `extendFiniteGalois h`, and `levelRestriction_mem_lowerRamificationGroup_iff`
  (same module, no unramifiedness needed) says that `levelRestriction h g ∈ G_i(M/K)` exactly when
  `g ∈ G_i(M/K₁)`. This is Serre's `H_i = G_i ∩ H` (*Local Fields*, IV §1, Proposition 2), the two
  realizations being compared through the equivalent valuations `closureValuation K Ω` and
  `closureValuation K₁ Ω` (`closureValuation_isEquiv`). Negative integer indices give the whole
  groups on both sides (`lowerRamificationGroupInt_of_neg`), non-negative ones the natural-index
  groups (`lowerRamificationGroupInt_natCast`, module
  `Langlands.Correspondence.Laumon.LadicSwanFiniteLevelSum`).
- `map_localWildInertia_eq_lowerRamificationGroup_one` is `map_localWildInertia` (module
  `Herbrand.IntegerUpperGroups`) at the integer index `1`.
- Wild inertia: `absoluteUpperWildInertia` (module `Herbrand.LocalAbsoluteImageProof`)
  characterizes `localWildInertia` as the elements whose restriction to every finite Galois level
  lies in its first lower group, for `K` and for `K₁`. If `τ.restrictScalars K` is wild, take a
  finite Galois level `N` of `Ω/K₁`; `exists_finiteGalois_ge` gives a level `M ⊇ K₁` of `Ω/K` with
  `N ≤ extendFiniteGalois h`. The restriction of `τ` to `M` lies in `G_1(M/K)`, hence the
  restriction to `extendFiniteGalois h` lies in `G_1(M/K₁)`, which is the image of the wild inertia
  of `K₁`; by `absoluteFiniteRestriction_mem_map_of_le` the restriction to `N` lies in the image of
  wild inertia, that is in `G_1(N/K₁)`. The converse is symmetric, with a level `M ⊇ L ∪ K₁` for a
  given level `L` of `Ω/K`.
- `finiteLevelLowerGroup_normal`: an intersection of the normal subgroup `localWildInertia K Ω`
  and the preimage of the normal subgroup `lowerRamificationGroupInt T K j`.
- `comap_restrictScalarsHom_finiteLevelLowerGroup`: membership in `P_j` is membership in wild
  inertia and a lower-group condition at `M`; both conditions transfer by the statements above.

## Sources

J.-P. Serre, *Local Fields*, GTM 67, Springer, 1979 (`serre-1979-local-fields`), IV §1,
Proposition 2, p. 62 (the lower ramification groups of a subgroup `H` are `H ∩ G_i`), and IV §3,
Remark 1, p. 75 (the ramification filtration of `Gal(Ω/K)` as a limit over the finite Galois
levels). The description of wild inertia through the first lower groups at all finite levels is
the Library's `absoluteUpperWildInertia`.

## Imports

`Langlands.Correspondence.Laumon.LadicSwanFiniteLevelSum` and
`Langlands.LocalFactor.Ramification.Herbrand.UnramifiedExtension`. Every declaration depends at
most on `propext`, `Classical.choice` and `Quot.sound`.
