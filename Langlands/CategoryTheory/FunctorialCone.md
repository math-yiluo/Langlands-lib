# Functorial cones of natural transformations

The module `Langlands.CategoryTheory.FunctorialCone` defines functorial cones of a natural
transformation with values in a pretriangulated category, and proves that maps between the
third vertices of functorial cones can be carried over to any other family of distinguished
triangles on the same morphisms, together with the relations they satisfy. Everything in the
module is proved; it contains no hypotheses beyond those of its statements.

## Why

In a pretriangulated category `D` every morphism `u : X ⟶ Y` lies in a distinguished triangle
`X ⟶ Y ⟶ Z ⟶ X[1]`, and two such triangles are isomorphic by an isomorphism that is the identity
on `X` and `Y`, but this isomorphism is not unique. A morphism of arrows extends to a morphism of
triangles, again not uniquely. So a choice of a cone for each morphism is not a functor, and maps
chosen between the third vertices by the axioms satisfy no identities in general (functoriality,
unit or composition laws). If the morphisms are the components `α.app X` of a natural
transformation and a functorial choice of cones exists, the maps induced by that choice do satisfy
such identities, and the module shows that they can be carried to any other choice of
distinguished triangles.

## Definitions

Let `α : F ⟶ G` be a natural transformation of functors `C ⥤ D` with `D` pretriangulated.

- `FunctorialCone α`: a functor `H : C ⥤ D` (`functor`) with natural transformations
  `mor₂ : G ⟶ H` and `mor₃ : H ⟶ F ⋙ [1]` such that every triangle
  `F X ⟶ G X ⟶ H X ⟶ F X[1]` (with first morphism `α.app X`) is distinguished.
  `FunctorialCone.triangle X` is this triangle and `FunctorialCone.triangleMap g` the morphism of
  triangles `(F g, G g, H g)` of a morphism `g : X ⟶ Y` of `C`.
- `FunctorialCone.comparison hd`: for a distinguished triangle `F X ⟶ G X ⟶ Z ⟶ F X[1]` with
  first morphism `α.app X`, a chosen isomorphism of triangles from it to `H.triangle X` that is
  the identity on the first two vertices (it exists by `FunctorialCone.exists_iso`, from the
  uniqueness of cones up to isomorphism, Mathlib's `exists_iso_of_arrow_iso`);
  `FunctorialCone.thirdIso hd : Z ≅ H X` is its third component.
- For a family `hd` of distinguished triangles `F X ⟶ G X ⟶ Z X ⟶ F X[1]` on the morphisms
  `α.app X`:
  - `FunctorialCone.transportMap hd g : Z X ⟶ Z Y` is `H g` conjugated by the isomorphisms
    `thirdIso`;
  - for a second functorial cone `H'` of `α' : F' ⟶ G'` (functors `C' ⥤ D'`) with a family `hd'`
    of triangles with third vertices `Z' X'`, a functor `E : D ⥤ D'` and a map
    `φ : E(H X) ⟶ H' X'`, `FunctorialCone.transportHom hd H' hd' E φ : E(Z X) ⟶ Z' X'` is
    `E(thirdIso) ≫ φ ≫ thirdIso'⁻¹`.

## Results

With the notation above (and a third cone `H''` with family `hd''` where needed):

- `transportMap_id`, `transportMap_comp`: the transported maps of a family form a functor.
- `exists_triangleHom_transportMap`: `transportMap hd g` is the third component of a morphism
  of triangles over `F g` and `G g`.
- `transportHom_id_functor`, `transportHom_id`: transport along the identity functor gives back
  `transportMap` and the identity.
- `exists_mapTriangle_hom_transportHom`: if `E` commutes with the shift and `θ` is a morphism of
  triangles from `E` applied to `H.triangle X` to `H'.triangle X'`, there is a morphism of
  triangles from `E` applied to the triangle of `Z X` to the triangle of `Z' X'` with the same
  first two components as `θ` and third component `transportHom hd H' hd' E θ.hom₃`.
- `map_transportMap_comp_transportHom`, `transportHom_comp_transportMap`,
  `map_transportHom_comp_transportHom`, `app_comp_transportHom`: composites of transported maps,
  and of a natural transformation followed by a transported map, are the transports of the
  corresponding composites (the comparison isomorphisms cancel).
- `isIso_transportHom`: the transport of an isomorphism is an isomorphism.
- Relations are transported: `transportHom_naturality` (naturality squares),
  `transportHom_eq_app` (a map equal to a component of a natural transformation `E ⟶ 𝟭 D`, such
  as a unit isomorphism), `transportHom_eq_app_comp_map_comp` (a composition law
  `φ = η ≫ E₂(φ₁) ≫ φ₂` with `η : E ⟶ E₁ ⋙ E₂`),
  `transportHom_comp_transportMap_eq_app_comp_map_comp` (a transitivity law with a map of the
  target cone appended), and `map_transportHom_comp_transportHom_comp_transportMap` (an
  intertwining relation `T(a) ≫ c ≫ H' g = η ≫ E'(c ≫ H' g) ≫ a'` with
  `η : E ⋙ T ⟶ T ⋙ E'`). In each case, if the maps between third vertices of the functorial
  cones satisfy the relation, their transports satisfy the same relation with the components of
  the natural transformations taken at the `Z X`.

## Provenance

This is internal infrastructure built on Mathlib's pretriangulated categories
(`Mathlib.CategoryTheory.Triangulated.Pretriangulated`, `Mathlib.CategoryTheory.Triangulated.Functor`).
The non-functoriality of cones is standard (Verdier's axioms give the extension of a morphism of
arrows to a morphism of triangles without uniqueness); the module records only the formal
consequence that a functorial choice of cones, where it exists, makes the induced maps on any
other choice of cones satisfy the same identities.
