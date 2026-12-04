# Tensoring mapping cone triangles with a complex in the derived category

Let `C` be a Grothendieck abelian monoidal category whose tensor product is
additive in each variable, with the hypotheses under which the
weil-conjectures package builds the derived tensor product on
`DerivedCategory C` (closed braided monoidal structure, functorial flat
resolutions). For a morphism of cochain complexes `f : K ⟶ L` and a complex
`P`, this module compares two triangles in the derived category:

* the image under `Q` of the mapping cone triangle
  `K ⟶ L ⟶ cone f ⟶ K[1]`, tensored on the right with `Q P` (the functor
  `- ⊗ Q P` with its commutation with shifts
  `DerivedCategory.commShiftTensorRight`);
* the image under `Q` of the mapping cone triangle of
  `f ⊗ 𝟙 P : K ⊗ P ⟶ L ⊗ P`.

## Chain level

The section `ChainLevel` concerns the isomorphism of complexes
`CochainComplex.mapBifunctorMappingCone₁Iso f P : cone f ⊗ P ≅ cone (f ⊗ 𝟙 P)`
of the weil-conjectures package (the tensor product of complexes being
`HomologicalComplex.mapBifunctor` for `curriedTensor C`). It proves:

* `mapBifunctorMap_comp_id`, `mapBifunctorMap_id_comp`,
  `mapBifunctorMap_interchange`, `mapBifunctorMap_comm`: functoriality of
  `HomologicalComplex.mapBifunctorMap` in each variable, from the functor
  laws of Mathlib's `Functor.map₂CochainComplex`;
* `mapBifunctorMappingCone₁Iso_inv_naturality` and
  `mapBifunctorMappingCone₁Iso_hom_naturality`: the isomorphism is natural
  with respect to a commutative square `φ₁ ≫ b = a ≫ φ₂`, the map of cones
  `mappingCone.map φ₁ φ₂ a b` tensored with `P` corresponding to the map of
  cones of the tensored square;
* `mapBifunctorMappingCone₁Iso_inv_naturality_right` and
  `mapBifunctorMappingCone₁Iso_hom_naturality_right`: the isomorphism is
  natural in `P`.

The proofs for the inverse check the two components of a morphism out of a
mapping cone (`mappingCone.ext_from_iff`): on the summand `inl` the formula
for the cochain `ι₁` of the weil-conjectures construction on each summand
`K^p ⊗ P^q`, and on the summand `inr` the formula
`inr ≫ inv = inr ⊗ 𝟙 P` together with functoriality of the tensor product.
The statements for the isomorphism follow by composing with it.
`map₂MappingConeTriangleIso_hom_hom₁`, `_hom₂`, `_hom₃` record the components
of the isomorphism of triangles
`CochainComplex.map₂CochainComplexFlipObjMapMappingConeTriangleIso`
(identities on the first two vertices, `mapBifunctorMappingCone₁Iso` on the
third).

## Derived category

* `tensorRightQ P` is the natural transformation
  `Q L ⊗ Q P ⟶ Q (L ⊗ P)` in `L`: the tensorator `Functor.LaxMonoidal.μ Q L P`
  of the localization functor (`tensorRightQ_app`).
* `commShift_tensorRightQ` states that it commutes with the shifts, from the
  second statement of the weil-conjectures result
  `nativeDerivedClosedTensorShifts` (the tensorator is compatible with the
  shift in the first variable, for all complexes) and the identification of
  the shift isomorphism of `- ⊗ P` on complexes with
  `CochainComplex.mapBifunctorShift₁Iso`.
* `isIso_μ_of_kFlat_right`, `isIso_tensorRightQ`: the tensorator is invertible
  when `P` is K-flat, by the weil-conjectures criterion
  `DerivedMonoidal.isIso_counit_app_app_of_kFlat_right` in the homotopy
  category.
* `tensorMappingConeTriangleHom f P` is the morphism of triangles from
  `(- ⊗ Q P)` applied to `Q` of the mapping cone triangle of `f` to `Q` of the
  mapping cone triangle of `f ⊗ 𝟙 P`. It is the composite of the
  isomorphisms `Functor.mapTriangleCompIso`, the triangle morphism
  `DerivedCone.mapTriangleNatTrans (tensorRightQ P)` given by the tensorator
  on each vertex, and `Q` of the isomorphism of triangles
  `CochainComplex.map₂CochainComplexFlipObjMapMappingConeTriangleIso`. Its
  components are the tensorators `μ Q K P`, `μ Q L P` and
  `μ Q (cone f) P ≫ Q (mapBifunctorMappingCone₁Iso f P).hom`
  (`tensorMappingConeTriangleHom_hom₁`, `_hom₂`, `_hom₃`).
* `isIso_tensorMappingConeTriangleHom`: it is an isomorphism when `P` is
  K-flat, since then all three components are.
* `tensorMappingConeTriangleHom_naturality`: for a commutative square
  `φ₁ ≫ b = a ≫ φ₂` of complexes, the comparison intertwines the map of
  triangles `(- ⊗ Q P)(Q(mappingCone.triangleMap φ₁ φ₂ a b))` with
  `Q(mappingCone.triangleMap)` of the tensored square. The components on the
  first two vertices are the naturality `Functor.LaxMonoidal.μ_natural_left`
  of the tensorator; the third uses it together with
  `mapBifunctorMappingCone₁Iso_hom_naturality`.
* `tensorMappingConeTriangleHom_naturality_right`: for `g : P ⟶ P'`, the
  comparison intertwines the morphism of triangles given by `- ◁ Q g` on each
  vertex (`DerivedCone.mapTriangleNatTrans` of
  `(curriedTensor _).flip.map (Q.map g)`, which commutes with the shifts by
  the instance `Functor.CommShift₂.commShift_flip_map`) with `Q` of the map of
  mapping cone triangles induced by `𝟙 ⊗ g`. The proof uses
  `Functor.LaxMonoidal.μ_natural_right` and
  `mapBifunctorMappingCone₁Iso_hom_naturality_right`.

These statements are the standard compatibility of mapping cones with the
tensor product of complexes (the tensor product with a fixed complex is a
triangulated functor on the homotopy category, and on the derived category
when it is computed by a K-flat complex), stated for the specific
constructions above.
