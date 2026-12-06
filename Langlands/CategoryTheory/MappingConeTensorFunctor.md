# Tensorators of functors on complexes and mapping cones

This module compares tensorators of functors on cochain complexes with mapping
cones. Its main results give the chain-level hypothesis `hcone` of the
exchange theorem `derivedConeTensorHom_exchange_hom₃` (module
`Langlands.CategoryTheory.DerivedConeTensorExchange`) from compatibilities of
the comparison transformations with tensorators.

All categories are Grothendieck abelian categories with closed braided
monoidal structures whose tensor products are additive in each variable
(`MonoidalPreadditive`), so that their categories of cochain complexes indexed
by `ℤ` are monoidal (the tensor product is the total complex of
`mapBifunctor` for `curriedTensor`). For complexes `K`, `L`, the inclusion of
the summand `K^p ⊗ L^q` into `(K ⊗ L)^n`, `p + q = n`, is `ιTensorObj`.

## Section `Cone`

Let `s : D ⥤ D'` be additive and lax monoidal, with a lax monoidal structure
on its degreewise functor on cochain complexes.

* `mappingCone_inl_v_map_f`, `mappingCone_inr_map`: the map of mapping cones
  induced by a commutative square is compatible with the inclusions `inl`
  (degreewise) and `inr`.
* `ι₁_v_mapBifunctorMappingCone₁Iso_hom`,
  `inr_whiskerRight_mapBifunctorMappingCone₁Iso_hom`: the isomorphism
  `mapBifunctorMappingCone₁Iso φ K₂ (curriedTensor D)` between
  `mappingCone φ ⊗ K₂` and the mapping cone of `φ ▷ K₂` (Mathlib) carries the
  first inclusion `ι₁` and `inr φ ▷ K₂` to the inclusions `inl` and `inr` of
  that mapping cone.
* `mapBifunctorMap_id_comp_whiskerRight`,
  `curriedTensor_map_app_ι_whiskerRight_f`, `inl_v_whiskerRight_ιTensorObj`:
  the right whiskering `f ▷ K` on summands, and the left inclusion of a
  mapping cone on summands of a tensor product.
* `map_inl_v_mapHomologicalComplexIso_hom`: `s` of the left inclusion of the
  mapping cone of `ψ`, followed by `mappingCone.mapHomologicalComplexIso ψ s`,
  is the left inclusion of the mapping cone of `s(ψ)`.
* **`mapBifunctorMappingCone₁Iso_hom_μ s hμ φ K₂`** (and the variant
  `mapBifunctorMappingCone₁Iso_hom_μ'`). Assume `hμ`: the tensorator of `s` on
  complexes is given on each summand by the tensorator of `s` on objects,
  `ιTensorObj ≫ (μ_s K L)^n = μ_s(K^p, L^q) ≫ s(ιTensorObj)`. Then for
  `φ : K₁ ⟶ L₁` and a complex `K₂`, the tensorator `μ_s(cone φ, K₂)` followed
  by `s` of `mapBifunctorMappingCone₁Iso` and by the comparison
  `mappingCone.mapHomologicalComplexIso` equals the comparison for `φ`
  whiskered by `s K₂`, followed by `mapBifunctorMappingCone₁Iso` for `s(φ)`
  and the map of mapping cones whose components are the tensorators
  `μ_s(K₁, K₂)` and `μ_s(L₁, K₂)`. The proof precomposes with the inverse
  isomorphisms and checks the two pieces given by `mappingCone.ext_from`:
  on `inr` both sides are `inr` after the tensorator; on `inl` the identity
  is checked on each summand with `hμ`, `inl_v_whiskerRight_ιTensorObj` and
  `map_inl_v_mapHomologicalComplexIso_hom`.
* `mappingCone_map_congr`: `mappingCone.map` depends only on the two
  morphisms of the square.
* `ιTensorObj_tensorHom_f`: on the summand `K₁^p ⊗ K₂^q`, the tensor product
  `f ⊗ g` of morphisms of complexes is `f^p ⊗ g^q`.
* `comp_mappingCone_map_comp₃_eq`: two composites of three maps of mapping
  cones agree when the composites of their first components and of their
  second components agree.
* `map_tensorHom_mapBifunctorMappingCone₁Iso_hom`: naturality of
  `mapBifunctorMappingCone₁Iso` for a map of mapping cones tensored with a
  morphism of complexes.

## Section `Exchange`

Let `τ : F ⟶ G` be a transformation of additive functors `C ⥤ D` and
`τ' : F' ⟶ G'` one of additive functors `C' ⥤ D'`, with chain tensor data
`tt : ChainTensorData τ` and `tt' : ChainTensorData τ'` (module
`Langlands.CategoryTheory.DerivedConeTensor`; for complexes `K`, `P` they give
`tt.a K P : F K ⊗ F P ⟶ F (K ⊗ P)` and `tt.b K P : G K ⊗ F P ⟶ G (K ⊗ P)`,
compatible with `τ`). Let `t : C ⥤ C'` and `s : D ⥤ D'` be additive, with
`a : F ⋙ s ⟶ t ⋙ F'` and `b : G ⋙ s ⟶ t ⋙ G'` such that
`s(τ) ≫ b = a ≫ τ'(t)` (hypothesis `comm`). The morphism of triangles
`mappingConeTriangleExchange τ τ' t s a b comm` (module
`Langlands.CategoryTheory.DerivedConeExchange`) exchanges the mapping cone
triangles of `τ` and `τ'` along `s` and `t`.

* `mappingConeTriangleExchange_app_hom₃`: its third component at `K` is the
  comparison `mappingCone.mapHomologicalComplexIso` followed by the map of
  mapping cones with components `a_K` and `b_K` (applied degreewise).
* **`mappingConeTriangleExchange_app_tensor_hom₃ tt tt' t s a b comm hμ hA hB K P`.**
  Assume lax monoidal structures on `s` and on the degreewise functors of `s`
  and `t` on complexes, `hμ` for `s` as above, and
  - `hA`: `μ_s(F K, F P) ≫ s(tt.a K P) ≫ a_{K⊗P} = (a_K ⊗ a_P) ≫ tt'.a (t K) (t P) ≫ F'(μ_t(K, P))`;
  - `hB`: `μ_s(G K, F P) ≫ s(tt.b K P) ≫ b_{K⊗P} = (b_K ⊗ a_P) ≫ tt'.b (t K) (t P) ≫ G'(μ_t(K, P))`,

  all functors applied degreewise to complexes. Then the tensorator of `s`
  at `(cone(τ_K), F P)`, followed by `s` of the comparison of
  `cone(τ_K) ⊗ F P` with the mapping cone of `τ_{K⊗P}` (built from
  `mapBifunctorMappingCone₁Iso` and the map of mapping cones with components
  `tt.a K P`, `tt.b K P`) and by the third component of the exchange at
  `K ⊗ P`, equals the third component of the exchange at `K` tensored with
  `a_P`, followed by the same comparison for `tt'` at `(t K, t P)` and the map
  of mapping cones with components `F'(μ_t(K, P))` and `G'(μ_t(K, P))`. This
  is the hypothesis `hcone` of `derivedConeTensorHom_exchange_hom₃`. The proof
  rewrites with `mapBifunctorMappingCone₁Iso_hom_μ'`, the naturality of
  `mappingCone.mapHomologicalComplexIso` and
  `map_tensorHom_mapBifunctorMappingCone₁Iso_hom`, which leaves two composites
  of three maps of mapping cones; `comp_mappingCone_map_comp₃_eq` identifies
  them using `hA` and `hB`.
* **`mapHomologicalComplex_μ_comp_app_tensor t s a hs hF hF' ht ha K P`.**
  For lax monoidal `F`, `F'`, `t`, `s` whose tensorators on complexes are
  given on each summand by their tensorators on objects (hypotheses `hs`,
  `hF`, `hF'`, `ht`, each of the form of `hμ`), if `a` is compatible with the
  tensorators on objects,

  `μ_s(F X, F Y) ≫ s(μ_F(X, Y)) ≫ a_{X⊗Y} = (a_X ⊗ a_Y) ≫ μ_{F'}(t X, t Y) ≫ F'(μ_t(X, Y))`

  (hypothesis `ha`), then `a` applied degreewise satisfies the same identity
  for the tensorators on complexes. This is `hA` for the chain tensor data
  whose first comparison is the tensorator of `F` on complexes. The proof
  checks the identity on each summand `K^p ⊗ P^q` of each degree, by the
  hypotheses, `ιTensorObj_tensorHom_f` and the naturality of `a`.
