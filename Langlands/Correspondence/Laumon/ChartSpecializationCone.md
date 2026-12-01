# The functorial cone of specialization on a strict chart

Module `Langlands.Correspondence.Laumon.ChartSpecializationCone`, namespace
`Langlands.Henniart.Laumon`. The main definition takes as a hypothesis the statement
`StrictTraitGenericPointsWeaklyEtaleStatement`
(`Langlands.Correspondence.Laumon.StrictTraitGenericWeaklyEtaleStatement`), which this module does
not prove; everything else is proved.

## Setting

For a strict chart `f : X ⟶ Spec A` with base map `ι : A →+* endStrictRing k` and a commutative
condensed ring `Λ`, the nearby cycles model `traitNearbyModel ι f`
(`Langlands.Correspondence.Laumon.NearbyCycles`) has total space `X^nr`, the inclusion
`i : X_s ⟶ X^nr` of the special fibre and the projection `j : X_η̄ ⟶ X^nr` from the geometric
generic fibre, obtained by base change from `Spec Ω_s ⟶ S^nr`. Specialization is the natural transformation

`chartSpecializationNatTrans Λ f : Li^* ⟶ Ψ`, with `Ψ = Lj^* ⋙ Rj_* ⋙ Li^*`,

of `Langlands.Correspondence.Laumon.VanishingCyclesFunctorialConeStatement`; its components are
`Li^*` of the unit of the derived adjunction `Lj^* ⊣ Rj_*` (`chartSpecialization_eq`). The
vanishing cycles are the cones of its components, and a cone in a triangulated category is not
functorial.

## Result

- `chartSpecializationCone Λ f h : FunctorialCone (chartSpecializationNatTrans Λ f)`, for
  `h : StrictTraitGenericPointsWeaklyEtaleStatement`: specialization has a functorial cone
  (`Langlands.CategoryTheory.FunctorialCone`), that is a functor `Φ'` with distinguished triangles
  `Li^* K ⟶ Ψ(K) ⟶ Φ'(K) ⟶ Li^* K[1]` natural in `K`.

On a K-injective complex `I` of module objects on `X^nr`, the triangle is the image of the mapping
cone triangle of the morphism of complexes `i^* I ⟶ i^* j_* j^* I` given by the unit of
`j^* ⊣ j_*`. The construction follows the principle of SGA 7 II, Exposé XIII, (1.4.2)–(1.4.2.2),
pp. 97–98: the triangle is formed on complexes and then passed to the derived category. Deligne
replaces the equivariant arrow by a degreewise split injection and forms the triangle using its
cokernel. Here the derived unit is computed on K-injective complexes, and the mapping cone
triangle of the resulting morphism of complexes is passed to the derived category.

## Declarations

- `weaklyEtale_traitNearbyModel_j h ι f`: the projection `j` is weakly étale. It is the composite of
  base changes of the two morphisms of the hypothesis `h`, and weakly étale morphisms are stable
  under base change and composition.
- `preservesKInjectiveComplexes_upperStar Λ g`: for a weakly étale morphism `g`, the pullback
  `(g)^*⟦Λ⟧` of module objects preserves K-injective complexes. It is right adjoint to the exact
  extension by zero (weil-conjectures' `weaklyEtaleLowerShriekUpperStarAdjunction`), and a right
  adjoint of an exact functor preserves K-injective complexes
  (`Adjunction.preservesKInjectiveComplexes`).
- `derivedUpperStarLowerStarAdjunction_unit_fac Λ g`: the unit of the derived adjunction
  `Lg^* ⊣ Rg_*` on the homotopy category, in terms of the unit of `g^* ⊣ g_*`, the counit of the
  left derived functor and the unit of the right derived functor. It is Mathlib's
  `Adjunction.derivedη_fac_app`.
- `chartConeTriangle Λ f`: the functor from the derived category of module objects on `X^nr` to
  triangles in that of `X_s`, defined as `derivedConeTriangle` of the unit of `j^* ⊣ j_*` followed
  by `i^*` (`Langlands.CategoryTheory.DerivedConeTriangle`, `whiskeredUnit` of
  `Langlands.CategoryTheory.DerivedUnitCone`). It does not depend on the hypothesis `h`, and its
  values are distinguished (`chartConeTriangle_distinguished`).
- `chartConeTriangleπ₁Iso Λ f : chartConeTriangle Λ f ⋙ π₁ ≅ Li^*` and
  `chartConeTriangleπ₂Iso Λ f h : chartConeTriangle Λ f ⋙ π₂ ≅ Ψ`: the first two vertices. The
  second uses `h`, through the K-injectivity of `j^* I`.
- `chartConeTriangle_mor₁ Λ f h`: under these identifications the first morphism of
  `chartConeTriangle Λ f` is `chartSpecializationNatTrans Λ f`.
- `chartSpecializationCone Λ f h` is `FunctorialCone.ofTriangleFunctor` of this data
  (`Langlands.CategoryTheory.FunctorialConeOfTriangle`).

The module applies `Langlands.CategoryTheory.DerivedUnitCone` to the functors `i^*`, `j^*`, `j_*`,
with `Li^*` and `Lj^*` the total left derived functors and the isomorphisms `αi`, `αj` the counits
of the left derived functors, which are isomorphisms because the pullbacks are exact.
