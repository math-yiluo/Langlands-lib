# Morphisms of triangles between two functorial cones from exchanges

Module `Langlands.CategoryTheory.FunctorialConeMapExchange`.

Let `T : C ⥤ Triangle D` and `T' : C' ⥤ Triangle D'` be functors to distinguished triangles, with
identifications `e₁, e₂` (resp. `e₁', e₂'`) of their first two vertices with functors `F, G`
(resp. `F', G'`) under which the first morphisms are `α : F ⟶ G` (resp. `α'`). The construction
`FunctorialCone.ofTriangleFunctor` (module `Langlands.CategoryTheory.FunctorialConeOfTriangle`)
gives functorial cones of `α` and `α'`. For functors `Ls : D ⥤ D'` (commuting with the shift)
and `Lg : C ⥤ C'`, and an exchange `Ex : T ⋙ Ls.mapTriangle ⟶ Lg ⋙ T'`:

- `FunctorialCone.mapExchangeTriangle … Ex P` is the morphism of triangles from `Ls` applied to the
  triangle of the first cone at `P` to the triangle of the second cone at `Lg P`: `Ex.app P`
  conjugated by the isomorphisms `ofTriangleFunctorTriangleIso` of the two cones.
- `mapExchangeTriangle_hom₁`: if, under `e₁` and `e₁'`, the first components of `Ex` are the
  components of `A : F ⋙ Ls ⟶ Lg ⋙ F'`, then the first component is `A.app P`.
- `mapExchangeTriangle_hom₂`: the same for the second components and `B : G ⋙ Ls ⟶ Lg ⋙ G'`.
- `mapExchangeTriangle_hom₃`: the third component is `(Ex.app P).hom₃`.

This is the two-functor form of `FunctorialCone.exchangeTriangle` (module
`Langlands.CategoryTheory.FunctorialConeExchange`), which treats exchanges `T ⋙ Ls.mapTriangle ⟶
Lg ⋙ T` of a single functor followed by a morphism `Lg P ⟶ P`. The category structures of `D` and
`D'` are named instance arguments `catD` and `catD'`, so that a user can fix them when several
instances are in scope.
