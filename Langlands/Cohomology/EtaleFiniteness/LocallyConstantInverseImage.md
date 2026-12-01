# Finite locally constant étale sheaves: slices and inverse images

This module proves two closure properties of the predicate
`Langlands.Cohomology.IsFiniteLocallyConstantEtaleSheaf` of
`Langlands.Cohomology.EtaleFiniteness.ProperStatement`. That predicate asks,
for a sheaf `T` of `R`-modules on the small étale site of a scheme `X` and for
every point `x` of `X`, for an étale `X`-scheme `U` whose image contains `x`,
a finite `R`-module `M`, and an isomorphism between the restriction
`EtalePullback.restriction U.hom` of `T` to the small étale site of `U` and
the constant sheaf with value `M` there.

## Setting

- `X : Scheme.{u}`; `X.Etale` is the category of étale `X`-schemes, and
  `X.smallEtaleTopology` its étale topology.
- For `V : X.Etale`, `X.smallEtaleTopology.over V` is Mathlib's induced
  topology on the slice category `Over V`, and
  `X.smallEtaleTopology.overPullback A V` restricts sheaves on `X.Etale` to
  sheaves on that slice site (precomposition with `Over.forget V`).
- `EtaleSlice.siteEquivalence V : Over V ≌ V.left.Etale` (module
  `Langlands.Geometry.EtaleSlice`) identifies the slice with the étale
  `V.left`-schemes. Its inverse sends `W ⟶ V.left` to the slice object
  `W ⟶ V.left ⟶ X`. The instance
  `EtaleSlice.siteEquivalence_inverse_isDenseSubsite` lets Mathlib's
  `Equivalence.sheafCongr` turn it into an equivalence of sheaf categories.
- `EtalePullback.restriction f A` (module `Langlands.Geometry.EtalePullback`)
  restricts sheaves along an étale morphism `f : Y ⟶ X`: its value on an
  étale `Y`-scheme `W` is the value of the sheaf on `W ⟶ Y ⟶ X`.
- `EtaleInverseImage.inverseImage f R` (module
  `Langlands.Geometry.EtaleInverseImage`) is the inverse image of sheaves of
  `R`-modules along an arbitrary morphism of schemes `f : Z ⟶ X`, left
  adjoint to the direct image.

## Declarations

### `overPullbackSliceRestrictionIso`

For `V : X.Etale` and any category `A`, an isomorphism of functors
`Sheaf X.smallEtaleTopology A ⥤ Sheaf V.left.smallEtaleTopology A`

```
overPullback A V ⋙ (sheafCongr of siteEquivalence V).functor ≅ EtalePullback.restriction V.hom A.
```

Both sides evaluate a sheaf `T` on `X` at the étale `X`-scheme
`W ⟶ V.left ⟶ X`, for `W` an étale `V.left`-scheme, and act the same way on
morphisms. So each component is the identity: the Lean proof takes
`ObjectProperty.isoMk _ (Iso.refl _)` for the components. Naturality reduces,
after removing the identity morphisms, to an equality of components that
holds by definition.

### `isFiniteLocallyConstantEtaleSheaf_of_overPullbackIso`

Let `T` be a sheaf of `R`-modules on `X`, `V : X.Etale` with surjective
structure map on points (`Function.Surjective V.hom.base`), and `M` a finite
`R`-module. Suppose the restriction of `T` to the slice site over `V` is
isomorphic to the restriction of the constant sheaf with value `M`. Then
`T` is finite locally constant.

The single object `V` serves for every point. Each point `x` of `X` lies in
the image of `V`, by surjectivity. The required isomorphism on the small étale
site of `V.left` is the composite of four isomorphisms:

1. `overPullbackSliceRestrictionIso`, inverted, at `T`;
2. the image of the given slice isomorphism under the `sheafCongr` functor;
3. `overPullbackSliceRestrictionIso` at the constant sheaf with value `M`;
4. `EtalePullback.constantPullbackIso V.hom` at `M` (module
   `Langlands.Geometry.EtaleConstantPullback`), which identifies the
   restriction of the constant sheaf with value `M` with the constant sheaf
   with value `M` on `V.left`.

### `IsFiniteLocallyConstantEtaleSheaf.inverseImage`

For any morphism of schemes `f : Z ⟶ X` and a finite locally constant sheaf
`T` of `R`-modules on `X`, the inverse image
`(EtaleInverseImage.inverseImage f R).obj T` is finite locally constant.

The Lean proof follows the usual argument. Let `z` be a point of `Z`. Take
`U`, `M` and the isomorphism `e` for the point `f z`, and a point `u` of `U`
over `f z`. Form the fiber product `P = U ×_X Z` with projections
`fst : P ⟶ U.left` and `snd : P ⟶ Z`. `snd` is étale, as the base change
of the étale `U.hom`. `Scheme.Pullback.exists_preimage_pullback` gives a
point of `P` over `u` and `z`, so `z` is in the image of `snd`. The étale
`Z`-scheme `snd` with the same finite module `M` serves for `z`. The
isomorphism is the composite of:

1. `EtaleInverseImage.inverseImageIsoRestriction snd`, inverted:
   restriction along the étale `snd` is the inverse image along `snd`;
2. `EtaleInverseImage.inverseImageComp`: the inverse image along `f` followed
   by the inverse image along `snd` is the inverse image along `snd ≫ f`;
3. `EtaleInverseImage.inverseImageCongr` for the fiber-product square
   `snd ≫ f = fst ≫ U.hom`;
4. `EtaleInverseImage.inverseImageComp`, inverted, for `fst` and `U.hom`;
5. the inverse image along `fst` of
   `EtaleInverseImage.inverseImageIsoRestriction U.hom` at `T` followed by
   `e`;
6. `EtaleInverseImage.inverseImageConstantIso fst` at `M` (module
   `Langlands.Geometry.EtaleInverseImageConstant`): the inverse image of a
   constant sheaf is the constant sheaf with the same value.

## Provenance

Both statements are derived. They are the standard facts that a sheaf
trivialized on one étale covering is locally constant, and that the inverse
image of a locally constant sheaf is locally constant (with the same values).
The proofs here use only the Library's comparison isomorphisms listed above:
no cited argument is needed beyond the definitions.

## Scope

- The module does not prove any finiteness of cohomology; it only supplies
  the hypothesis `IsFiniteLocallyConstantEtaleSheaf` of
  `ProperEtaleFinitenessStatement` in new situations.
- The slice criterion uses a single covering object with surjective structure
  map; covers by several objects are not treated.
