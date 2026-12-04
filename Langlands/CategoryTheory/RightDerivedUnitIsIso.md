# Right derived functors inverting a derived adjunction unit

Module `Langlands.CategoryTheory.RightDerivedUnitIsIso`, namespace `Langlands.DerivedUnit`.
Everything in the module is proved.

## Result

Let `f ⊣ g` be an adjunction between abelian categories `C` and `D`, where `g : D ⥤ C` is additive
and preserves K-injective complexes. Let `G : C ⥤ E` be an additive functor to a third abelian
category. All three categories have derived categories, and `C` and `D` have K-injective
resolutions. Suppose that

- `G` inverts the unit `M ⟶ g (f M)` of `f ⊣ g` at every object `M` (hypothesis `hη`), and
- `g ⋙ G`, applied degreewise, sends quasi-isomorphisms of complexes over `D` to
  quasi-isomorphisms (hypothesis `hgG`).

Let `L ⊣ Rg` be an adjunction between the derived categories, with `Rg` the right derived functor
of `g`. Assume its unit is computed on the homotopy category by the unit of `f ⊣ g`. That is,
there are isomorphisms `b Y : L (Qh Y) ≅ Qh (f Y)` such that the unit of `L ⊣ Rg` at `Qh Y`,
followed by `Rg (b Y)`, equals the image of the unit of `f ⊣ g` on the homotopy category followed
by the unit `g ⟶ Rg` of the right derived functor (hypothesis `hfac`). Then the right derived
functor `RG` inverts the unit of `L ⊣ Rg` at every object of the derived category
(`isIso_rightDerivedFunctor_map_derivedUnit`).

For pullback and direct image of sheaves of modules, `hfac` is the factorization
`derivedUpperStarLowerStarAdjunction_unit_fac` of the module
`Langlands.Correspondence.Laumon.ChartSpecializationCone`, with `b` given by the counit of the left
derived functor. This module applies to any adjunction of this shape.

The hypothesis that `G` inverts the unit of `f ⊣ g` concerns objects, not complexes. Applied
degreewise to a complex `I`, it gives a morphism of complexes `G I ⟶ G (g (f I))` that is
invertible. But `f I` need not be K-injective, so `g (f I)` need not compute `Rg (L I)`, and a
resolution `f I ⟶ J` is needed. The hypothesis on quasi-isomorphisms makes `G (g (f I)) ⟶ G (g J)`
a quasi-isomorphism.

## Declarations

- `isIso_Qh_map_quotient_map_iff`: a morphism of cochain complexes becomes invertible in the
  derived category through the homotopy category exactly when it is a quasi-isomorphism. This
  follows from Mathlib's `DerivedCategory.isIso_Q_map_iff_quasiIso` and the identification
  `DerivedCategory.quotientCompQhIso` of `Q` with the composite through the homotopy category.
- `quasiIso_map_of_iso`: an additive functor isomorphic to an additive functor that preserves
  homology preserves quasi-isomorphisms of cochain complexes, by naturality of the induced
  isomorphism of functors on complexes.
- `isIso_rightDerivedFunctor_map_comp_rightDerivedFunctorUnit`: let `I` be a K-injective complex
  over `C`, `Z` a complex over `D`, and `η : I ⟶ g Z` a morphism of complexes that `G` inverts in
  each degree. If `g ⋙ G` preserves quasi-isomorphisms, then `RG` inverts the image of `η` in the
  derived category followed by the unit `g Z ⟶ Rg Z` of the right derived functor.
- `isIso_rightDerivedFunctor_map_derivedUnit`: the result above.

## Proofs

`isIso_rightDerivedFunctor_map_comp_rightDerivedFunctorUnit`: choose a K-injective resolution
`i : Z ⟶ J`. Naturality of the unit `g ⟶ Rg` along `i` turns the morphism, followed by the
invertible `Rg (i)`, into the image of `w = η ≫ g (i)` followed by the unit at `J`. The latter is
invertible, since `J` is K-injective. `g J` is K-injective, because `g` preserves K-injective
complexes, and so is `I`, so the unit `G ⟶ RG` is invertible at both. Naturality of that unit
along `w` therefore reduces the claim to `G (w)` being a quasi-isomorphism. `G (η)` is an
isomorphism of complexes, because it is invertible in each degree. `G (g (i))` is a
quasi-isomorphism by the hypothesis on `g ⋙ G`.

`isIso_rightDerivedFunctor_map_derivedUnit`: every object `Y` of the derived category is
isomorphic to the image `Qh (q I)` of a K-injective complex `I`. Naturality of the unit of
`L ⊣ Rg` reduces the claim to `Y = Qh (q I)`. There `hfac`, together with Mathlib's
`Adjunction.mapHomotopyCategory_unit_app_quotient`, rewrites the unit followed by the invertible
`Rg (b (q I))` as the image of the unit of `f ⊣ g` on `I`, followed by the unit `g ⟶ Rg` at
`f I`. The previous lemma applies to `η` the unit of `f ⊣ g` on `I`, which `G` inverts in each
degree by hypothesis.

## Origin

This is standard derived-category reasoning. It compares a derived unit with an underived unit on
K-injective complexes, and every step is a naturality square or a computation with K-injective
resolutions in Mathlib's derived categories and right derived functors. It is used to pass from
the statement that sections over a strictly henselian local scheme invert the adjunction unit at
a point over the closed point to its derived form. That derived form is the identification of
derived sections with the derived stalk at the closed point.
