# Cohomology sheaves of complexes of sheaves, read on sections

For a complex `K` of sheaves of `R`-modules on a topological space `B`, the cohomology sheaf
`K.homology q` is the sheafification of the presheaf `W ↦ H^q(K(W))`. This module sets up that
presheaf and gives criteria, in terms of restriction maps of a presheaf, for its
sheafification to be zero or finite locally constant in the sense of
`TopCat.Sheaf.IsFiniteLocallyConstant` (module `Langlands.Topology.FiniteLocallyConstantSheaf`).

## Germs and sheafification

- `bijective_germ_of_bijective_map`: let `P` be a presheaf of modules and `W` an open set.
  Suppose every `y ∈ W` and every open `U ∋ y` admit an open `W' ⊆ W ∩ U` containing `y` with
  `P(W) → P(W')` bijective. Then every germ map `P(W) → P_y`, `y ∈ W`, is bijective.
  Injectivity: two sections with the same germ agree on some `W₀ ∋ y`, hence on a `W' ⊆ W₀`
  with bijective restriction from `W`. Surjectivity: a germ comes from some `s ∈ P(U)`, and
  `s|W'` comes from `P(W)`.
- `isFiniteLocallyConstant_presheafToSheaf`: if every point has an open neighbourhood `W` with
  `P(W)` finite and all germ maps from `W` bijective, the sheafification of `P` is finite
  locally constant. The model is `P(W)` with its map to the sections of the sheafification,
  since the stalk map of the unit `P → P⁺` is invertible
  (`TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso`).
- `isZero_presheafToSheaf`: if every point `t` has an open neighbourhood `W` with `P(W) = 0`
  and bijective germ map at `t`, the sheafification of `P` is zero. All its stalks vanish
  (`TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero`).
- `TopCat.Sheaf.IsFiniteLocallyConstant.of_iso`: finite local constancy is invariant under
  isomorphism of sheaves. The model is composed with the isomorphism.

## The cohomology presheaf of a complex

For `K : CochainComplex (ModuleSheaf B R) ℕ`:

- `sectionsOver R W` is the additive functor of sections over the open `W`, and
  `sectionsRestriction R i` the restriction natural transformation for `i : W' ⟶ W`.
- `presheafComplex R K` is the complex of underlying presheaves, and
  `homologyPresheaf R K q` its cohomology in the abelian category of presheaves.
- `homologyPresheafObjIso`: the value of `homologyPresheaf R K q` on `W` is the cohomology of
  the complex of sections over `W`. Evaluation at `W` is exact
  (`DerivedComparison.mapHomologyIso`).
- `homologyPresheafObjIso_naturality`: under these identifications, the restriction maps of
  the cohomology presheaf are the maps induced on cohomology by restriction of sections.
- `sheafifyHomologyPresheafIso`: the sheafification of `homologyPresheaf R K q` is isomorphic
  to the cohomology sheaf `K.homology q`. Sheafification is exact, and the counit of the
  sheafification adjunction identifies the sheafified complex with `K`.
