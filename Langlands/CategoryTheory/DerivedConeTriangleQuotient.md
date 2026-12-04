# The derived cone triangle on the second morphism of a distinguished triangle

Module `Langlands.CategoryTheory.DerivedConeTriangleQuotient`, namespace `Langlands.DerivedCone`.
Everything in the module is proved.

## Setting and result

Let `C` and `D` be abelian categories, and let `τ : F ⟶ G` be a natural transformation of additive
functors `F G : C ⥤ D`. The module `Langlands.CategoryTheory.DerivedConeTriangle` defines the
mapping cone triangles `F K ⟶ G K ⟶ cone(τ_K) ⟶ F K[1]` as a functor of the complex `K`
(`mappingConeTriangleFunctor τ`). When `C` has K-injective resolutions it also defines their
descent to the derived category, `derivedConeTriangle τ : D(C) ⥤ Triangle D(D)`. Write
`Φ = derivedConeThird τ` for its third vertex, the functor `derivedConeTriangle τ ⋙ Triangle.π₃`.
The cone of a morphism in a triangulated category is not functorial, so it is not automatic that
`Φ` turns distinguished triangles into distinguished triangles. The module proves the following
consequence of that property.

- `isIso_derivedConeTriangle_map_mor₂`: let `T = (X ⟶ Y ⟶ Z ⟶ X[1])` be a distinguished triangle
  in `D(C)`. If the third vertex of `derivedConeTriangle τ` at `X[1]` is zero, then the morphism
  `((derivedConeTriangle τ).map T.mor₂).hom₃ : Φ(Y) ⟶ Φ(Z)` is an isomorphism.

`derivedConeThirdIso τ I` identifies `Φ(Q I)` with the image in `D(D)` of the mapping cone of
`τ_I`, for a K-injective complex `I`. It is the third component of the isomorphism
`derivedConeTriangleFac τ`.

## Chain level

The first section works with complexes in an abelian category `D`. Take two composable
commutative squares of complexes

```
K₁ --a₁--> K₂ --a₂--> K₃
|φ₁        |φ₂        |φ₃
L₁ --b₁--> L₂ --b₂--> L₃
```

with `a₁ ≫ a₂ = 0` and `b₁ ≫ b₂ = 0`. The maps `mappingCone.map` of the two squares form a short
complex `cone(φ₁) ⟶ cone(φ₂) ⟶ cone(φ₃)` (`mappingConeShortComplex`; its composite vanishes by
`mappingCone_map_eq_zero`). Suppose both rows are split in each degree. That means there are maps
`rK`, `sK`, `rL`, `sL` with `a₁ ≫ rK = 𝟙`, `sK ≫ a₂ = 𝟙` and `rK ≫ a₁ + a₂ ≫ sK = 𝟙`, and likewise
for the `b`. A mapping cone is `L ⊕ K[1]` in each degree, so the row splittings combine into a
splitting of the cone sequence in each degree:

- `mappingConeRetraction` is `fst ≫ rK ≫ inl + snd ≫ rL ≫ inr`, and `mappingConeSection` is
  `fst ≫ sK ≫ inl + snd ≫ sL ≫ inr`.
- `mappingCone_map_f_comp_retraction`, `mappingConeSection_comp_map_f` and
  `mappingConeRetraction_add_section` are the three identities of a splitting. Each is checked
  on the two summands with `mappingCone.ext_from`.
- `mappingConeShortComplexSplitting` assembles them into a `ShortComplex.Splitting` in each degree.

Hence `mappingConeShortComplex_shortExact`: the sequence of mapping cones is short exact, by
Mathlib's `HomologicalComplex.shortExact_of_degreewise_shortExact`. If the image of `cone(φ₃)` in
the derived category is zero, then `isIso_Q_map_mappingCone_map` shows that the image of
`cone(φ₁) ⟶ cone(φ₂)` is an isomorphism. A short exact sequence of complexes gives a
distinguished triangle in the derived category (Mathlib's
`DerivedCategory.triangleOfSES_distinguished`), and a distinguished triangle with zero third
vertex has invertible first morphism (`Triangle.isZero₃_iff_isIso₁`).

## Complexes of the source

- `isKInjective_mappingCone`: the mapping cone of a morphism of K-injective complexes is
  K-injective. In the homotopy category the K-injective complexes are the right orthogonal of the
  acyclic complexes (`CochainComplex.isKInjective_iff_rightOrthogonal`). This right orthogonal is
  closed under extensions in distinguished triangles (`ObjectProperty.ext_of_isTriangulatedClosed₃`),
  and the mapping cone triangle is distinguished there.
- `isIso_Q_map_mappingConeTriangleFunctor_map_inr`: for a morphism of complexes `u : I ⟶ J`,
  suppose the image in `D(D)` of the mapping cone of `τ_{I[1]}` is zero. Then the map of mapping
  cones of `τ` along `inr : J ⟶ cone(u)` becomes an isomorphism in `D(D)`. The sequence
  `J ⟶ cone(u) ⟶ I[1]` of the rotated mapping cone triangle is degreewise split (Mathlib's
  `mappingCone.triangleRotateShortComplexSplitting`). The additive functors `F` and `G` preserve
  its splitting identities degreewise. The squares are naturality squares of `τ`, so
  `isIso_Q_map_mappingCone_map` applies. In the proof the connecting morphism and the splitting
  maps are introduced as opaque data satisfying the identities, so that only those identities
  are used.

## The derived statement

The proof of `isIso_derivedConeTriangle_map_mor₂` goes as follows.

1. Choose K-injective complexes `I` and `J` with `X ≅ Q I` and `Y ≅ Q J`
   (`DerivedCategory.exists_iso_Q_obj_of_isKInjective` of weil-conjectures). Choose a morphism of
   complexes `u : I ⟶ J` whose image is `T.mor₁` under these isomorphisms. It exists because
   maps in the derived category into a K-injective complex lift to complexes
   (`CochainComplex.IsKInjective.exists_Q_map_eq` of weil-conjectures).
2. The triangle `T` is isomorphic to the image of the mapping cone triangle of `u`, by an
   isomorphism extending the two given ones (`Pretriangulated.exists_iso_of_arrow_iso`). Hence the
   arrow `T.mor₂` is isomorphic to the image of `inr : J ⟶ cone(u)`, and applying `Φ` gives an
   isomorphism of arrows `Φ(T.mor₂) ≅ Φ(Q inr)`.
3. The complex `cone(u)` is K-injective (`isKInjective_mappingCone`). So `inr` is a morphism of
   K-injective complexes, and the natural isomorphism `derivedConeTriangleFac τ` identifies
   `Φ(Q inr)` with the image of the map of mapping cones of `τ` along `inr`
   (`NatIso.isIso_map_iff`).
4. The hypothesis is transported along `X[1] ≅ (Q I)[1] ≅ Q(I[1])`, using the commutation of `Q`
   with shifts. Mathlib's instance that shifts of K-injective complexes are K-injective then lets
   `derivedConeThirdIso τ (I[1])` rewrite it as the vanishing of the image of the mapping cone of
   `τ_{I[1]}`. Then `isIso_Q_map_mappingConeTriangleFunctor_map_inr` gives the conclusion.

## Origin

The result is the formal step used at the end of the proof of
[Fu (2014), Lemma 4.1](https://intlpress.com/site/pub/files/_fulltext/journals/mrl/2014/0021/0001/MRL-2014-0021-0001-a008.pdf),
printed p. 113. There a vanishing cycles functor is applied to the distinguished triangle
`K' ⟶ K ⟶ j_! RΦ_η(K) ⟶`, which gives a distinguished triangle. The vanishing cycles of `K'` are
zero, so the second morphism induces an isomorphism on vanishing cycles. Vanishing cycles are the
third vertex of the cone of a specialization map. This module proves the corresponding property
for the third vertex of any `derivedConeTriangle τ`, assuming the vanishing at `X[1]`, without
proving that this vertex is a triangulated functor. The chain-level argument uses only the
standard facts cited above from Mathlib and weil-conjectures: mapping cones, degreewise split
short exact sequences and their distinguished triangles, and K-injective complexes.
