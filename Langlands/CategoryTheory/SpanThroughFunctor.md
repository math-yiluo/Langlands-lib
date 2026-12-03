# Lifting generators of morphism groups through a comparison

`MapGenerates T' X X₀ M` says that each morphism from `X` to `T' M` is a sum of
composites `g ≫ T'.map m` with `g : X ⟶ T' X₀` and `m : X₀ ⟶ M`. The sums are
indexed by multisets of pairs. `MapGenerates.of_iso` transports this property
along isomorphisms of the two sources.

`mapGenerates_of_isIso_comparison` obtains this property from the comparison
`coyonedaSectionsExtendScalarsComparison` of weil-conjectures. For a pure
tensor `a ⊗ m`, the image is `(c a) ≫ e.inv ≫ T.map m` using the unit
tensor formula, linearity and the action by precomposition. Tensor product
induction writes the image of every tensor as a sum of these composites.
Surjectivity of the comparison supplies a tensor for every morphism in the
target sections.

`exists_eq_sum_comp_map_of_mapGenerates` uses a natural isomorphism
`T ⋙ H ≅ H₀ ⋙ T'` and an isomorphism `ε : U ≅ T U₀`. For `u : U ⟶ T Y₀`,
write the image of `H.map u` under the natural comparison as a sum given by
`MapGenerates`. Lift each integral map from `H₀ U₀` to `H₀ Y₀` using
surjectivity on this Hom group. The coefficient maps in the sum become
endomorphisms of `H U` after transport by the comparison at `U₀` and `H ε`.
Lift them to endomorphisms of `U`. Naturality, additivity of `H` and
injectivity on the Hom group out of `U` then identify `u` with the sum of
`t ≫ ε.hom ≫ T.map v` for the chosen lifts `t` and `v`. The version with
`_of_iso` composes with an isomorphism of the target. For modules,
`exists_finset_sum_smul_of_exists_multiset` uses membership in the span and
`Finsupp.mem_span_range_iff_exists_finsupp` to combine repeated generators
into one coefficient per index.
