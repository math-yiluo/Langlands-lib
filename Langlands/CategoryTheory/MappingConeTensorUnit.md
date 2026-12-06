# Mapping cones tensored with the unit complex

Let `C` be a Grothendieck abelian closed braided monoidal category whose
tensor product is additive in each variable (`MonoidalClosed`,
`BraidedCategory`, `MonoidalPreadditive`); closedness and braiding are used
for the monoidal structure on cochain complexes over `C`. Let `φ : K ⟶ L` be a morphism
of cochain complexes over `C` indexed by `ℤ`. Write `φ ⊗ 𝟙` for
`mapBifunctorMap φ (𝟙 𝟙) (curriedTensor C)`, and
`mapBifunctorMappingCone₁Iso φ 𝟙 : cone(φ) ⊗ 𝟙 ≅ cone(φ ⊗ 𝟙)` for the
isomorphism from the tensor product of the mapping cone of `φ` and the unit
complex to the mapping cone of `φ ⊗ 𝟙`.

* `rightUnitor_inv_comm`, `rightUnitor_comm`: naturality of the inverse right
  unitor and of the right unitor along `φ`, with `φ ⊗ 𝟙` written as above.
  They make the right unitors of `K` and `L` a morphism of arrows between
  `φ` and `φ ⊗ 𝟙`.
* `rightUnitor_inv_mappingCone`: `(ρ_ (cone φ))⁻¹ : cone(φ) ⟶ cone(φ) ⊗ 𝟙`
  is the map of mapping cones `cone(φ) ⟶ cone(φ ⊗ 𝟙)` of the inverse right
  unitors of `K` and `L` (`mappingCone.map`), followed by the inverse arrow
  `(mapBifunctorMappingCone₁Iso φ 𝟙).inv : cone(φ ⊗ 𝟙) ⟶ cone(φ) ⊗ 𝟙`.
* `rightUnitor_hom_mappingCone`: `ρ_ (cone φ) : cone(φ) ⊗ 𝟙 ⟶ cone(φ)` is the
  forward arrow `(mapBifunctorMappingCone₁Iso φ 𝟙).hom : cone(φ) ⊗ 𝟙 ⟶
  cone(φ ⊗ 𝟙)` followed by the map of mapping cones of the right unitors of
  `K` and `L`.
* `tensorMappingConeTriangleHom_unit_hom₃`: assume in addition, as in the
  module `Langlands.CategoryTheory.MappingConeTensorTriangle`, that `C` has a
  derived category `D(C)` and functorial flat resolutions, so that `D(C)`
  carries the derived tensor product and the localization functor
  `Q : C(C) ⥤ D(C)` from cochain complexes is lax monoidal. Then in `D(C)`,
  `Q(cone φ) ◁ ε_Q`, followed by the third component of the morphism of
  triangles `tensorMappingConeTriangleHom φ 𝟙` (module
  `Langlands.CategoryTheory.MappingConeTensorTriangle`) and by `Q` of the map
  of mapping cones of the right unitors, is the right unitor of `Q(cone φ)`.
  Here `ε_Q` is the unit comparison of `Q`.

These are internal lemmas for the unit law of the tensor comparison of
derived cone triangles (module `Langlands.CategoryTheory.DerivedConeTensorUnit`).

## Proof

`rightUnitor_inv_comm` and `rightUnitor_comm` are Mathlib's
`rightUnitor_inv_naturality` and `rightUnitor_naturality`.

`rightUnitor_inv_mappingCone` is checked degreewise. A morphism out of a mapping
cone in degree `n` is determined by its composites with `inl` (from `K` in
degree `n + 1`) and `inr` (from `L` in degree `n`)
(`mappingCone.ext_from_iff`). On `inl`, the map of mapping cones commutes with
`inl` up to the inverse right unitor of `K`. The inverse of
`mapBifunctorMappingCone₁Iso` sends `inl` of `φ ⊗ 𝟙` to the inclusion of the
corresponding summand (`inl_v_mapBifunctorMappingCone₁Iso_inv`). In degree `n + 1`, the
inverse right unitor of a complex tensored with the unit complex first applies
the inverse right unitor of `C` to the object in degree `n + 1`, then the
whiskered inverse identification of the unit complex in degree `0` with the
unit object, then the inclusion of the summand of degree `(n + 1, 0)`
(`HomologicalComplex.rightUnitor'_inv`), and the inclusions are compatible
with the identification (`mapBifunctorMappingCone₁Iso.ι_ι₁`, with no sign in
this summand). The two sides then agree by naturality of the right unitor
and the exchange law. On `inr`, the map of mapping cones commutes with `inr`
up to the inverse right unitor of `L`, and the inverse identification is
compatible with `inr` (`mapBifunctorMappingCone₁Iso.inr_inv`). The two sides
then agree by naturality of the inverse right unitor along `inr`.

`rightUnitor_hom_mappingCone` follows by cancelling `(ρ_ (cone φ))⁻¹`. The
composite of the maps of mapping cones of the inverse right unitors and of the
right unitors is the identity (`mappingCone.map_comp`, `mappingCone.map_id`).

For `tensorMappingConeTriangleHom_unit_hom₃`, the third component of
`tensorMappingConeTriangleHom φ 𝟙` is the tensorator `μ_Q` of `Q` followed by
`Q` of `mapBifunctorMappingCone₁Iso`
(`tensorMappingConeTriangleHom_hom₃`). By `rightUnitor_hom_mappingCone`, the
composite is `(Q(cone φ) ◁ ε_Q) ≫ μ_Q ≫ Q(ρ_ (cone φ))`. This is the right
unitor by the right unitality of the lax monoidal functor `Q`.
