# The derived cone triangle of a natural transformation of additive functors

Module `Langlands.CategoryTheory.DerivedConeTriangle`, namespace `Langlands.DerivedCone`.
Everything in the module is proved.

## Setting and result

Let `C` and `D` be abelian categories with derived categories, `C` with K-injective resolutions
(weil-conjectures' `CategoryTheory.Abelian.HasKInjectiveResolutions`), and let `τ : F ⟶ G` be a
natural transformation of additive functors `F G : C ⥤ D`. Weil-conjectures defines the total
right derived functors `R(F)`, `R(G) : D(C) ⥤ D(D)` (`Functor.rightDerivedFunctor`) and the
derived natural transformation `Functor.rightDerivedFunctorNatTrans τ : R(F) ⟶ R(G)`.

In a triangulated category the cone of a morphism is not functorial. The module shows that the
cones of the morphisms `(Rτ)_X` can nevertheless be chosen functorially in `X`:

- `rightDerivedFunctorialCone τ : FunctorialCone (Functor.rightDerivedFunctorNatTrans τ)`
  (`Langlands.CategoryTheory.FunctorialCone`).

The cone is the image of the mapping cone of `τ` on K-injective complexes: on a K-injective
complex `I`, `R(F)` and `R(G)` are computed by `F I` and `G I`, the morphism `(Rτ)_{Q I}` is the
image of the morphism of complexes `τ_I : F I ⟶ G I`, and the mapping cone of `τ_I` is functorial
in the complex `I`.

## Construction

1. *Complexes.* `mappingConeTriangleFunctor τ : CochainComplex C ℤ ⥤ Triangle (CochainComplex D ℤ)`
   sends a complex `K` to Mathlib's `CochainComplex.mappingCone.triangle` of the morphism
   `τ_K : F K ⟶ G K` (`NatTrans.mapHomologicalComplex`), that is
   `F K ⟶ G K ⟶ cone (τ_K) ⟶ F K[1]`, and a morphism `f` to `mappingCone.triangleMap` of the
   square `(F f, G f)`. It is a functor by `mappingCone.map_id` and `mappingCone.map_comp`.
2. *K-injective complexes.* `kInjectiveConeTriangle τ` is its restriction to the category
   `CochainComplex.KInjectives C` of K-injective complexes, followed by `Q.mapTriangle`, where
   `Q : CochainComplex D ℤ ⥤ DerivedCategory D`. Its values are distinguished
   (`kInjectiveConeTriangle_distinguished`, Mathlib's
   `DerivedCategory.mappingCone_triangle_distinguished`). It sends quasi-isomorphisms to
   isomorphisms (`isInvertedBy_kInjectiveConeTriangle`): a quasi-isomorphism `f` between
   K-injective complexes is a homotopy equivalence (`CochainComplex.IsKInjective.quasiIso_iff`),
   so `F f` and `G f` are homotopy equivalences and become isomorphisms in the derived category;
   the third component is then an isomorphism because the two triangles are distinguished
   (`isIso₃_of_isIso₁₂`).
3. *Derived category.* The functor `CochainComplex.KInjectives.ι ⋙ Q` from K-injective complexes
   to `DerivedCategory C` is a localization at the quasi-isomorphisms (weil-conjectures, module
   `FromJoel.Algebra.Homology.DerivedCategory.DerivabilityStructureKInjectives`). So
   `kInjectiveConeTriangle τ` descends to
   `derivedConeTriangle τ : DerivedCategory C ⥤ Triangle (DerivedCategory D)`
   (`Localization.lift`), with the isomorphism `derivedConeTriangleFac τ` between its restriction
   to K-injective complexes and `kInjectiveConeTriangle τ`. Its values are distinguished
   (`derivedConeTriangle_distinguished`): every object is isomorphic to `Q I` with `I`
   K-injective.
4. *The first two vertices.* For a K-injective complex `I`, weil-conjectures gives
   `Functor.rightDerivedFunctorObjQIso I : R(F)(Q I) ≅ Q (F I)`. The module computes its inverse
   from the unit of the derived functor (`rightDerivedFunctorObjQIso_inv`) and proves that it is
   natural in `I` (`rightDerivedFunctorObjQIso_inv_naturality`,
   `rightDerivedFunctorObjQIso_hom_naturality`) and in the functor
   (`rightDerivedFunctorObjQIso_inv_natTrans`: under these isomorphisms `(Rτ)_{Q I}` is
   `Q (τ_I)`). Hence `R(F)` lifts the functor `I ↦ Q (F I)` on K-injective complexes
   (`rightDerivedFunctorKInjectivesIso`), and the uniqueness of lifts along a localization gives
   `derivedConeTriangleπ₁Iso τ : derivedConeTriangle τ ⋙ π₁ ≅ R(F)` and
   `derivedConeTriangleπ₂Iso τ : derivedConeTriangle τ ⋙ π₂ ≅ R(G)`, with components on `Q I`
   given by `derivedConeTriangleπ₁Iso_hom_app` and `derivedConeTriangleπ₂Iso_hom_app`.
5. *The first morphism.* `derivedConeTriangle_mor₁`: under these two isomorphisms the first
   morphism of `derivedConeTriangle τ` is `Functor.rightDerivedFunctorNatTrans τ`. It is checked
   on the objects `Q I`, `I` K-injective (`natTrans_ext_kInjective`).
6. `rightDerivedFunctorialCone τ` is `FunctorialCone.ofTriangleFunctor`
   (`Langlands.CategoryTheory.FunctorialConeOfTriangle`) of this data.

## Other declarations

- `natTrans_ext_kInjective`: two natural transformations between functors on `DerivedCategory C`
  are equal if they agree on the objects `Q I` for `I` K-injective.
- `paste₂`, `paste₃`, `comp_aux`, `iso_comm_symm`: elementary lemmas on commutative squares in a
  category, used to assemble naturality squares.

## Why the K-injective complexes

The naturality proofs never use a functorial K-injective resolution: a functor or a natural
transformation on `DerivedCategory C` is determined by its restriction to the category of
K-injective complexes and morphisms of complexes, because the derived category is a localization
of that category.
