# Transport of intertwining relations through a commutation isomorphism

Module `Langlands.CategoryTheory.FunctorialConeIntertwining`. Pure category theory about
functorial cones (module `Langlands.CategoryTheory.FunctorialCone`).

## Setting

`H : FunctorialCone α` and `H' : FunctorialCone α'` are functorial cones of natural
transformations `α : F ⟶ G` (functors `C ⥤ D`) and `α' : F' ⟶ G'` (functors `C' ⥤ D'`) to
pretriangulated categories, and `hd`, `hd'` are families of distinguished triangles on the
morphisms `α.app X`, `α'.app X'` with third vertices `Z X`, `Z' X'`. The maps `transportHom` and
`transportMap` carry maps between third vertices of the cones to maps between the `Z`'s by
conjugation with the comparison isomorphisms. `E : D ⥤ D`, `T : D ⥤ D'`, `E' : D' ⥤ D'` are
functors and `q : T ⋙ E' ≅ E ⋙ T` a natural isomorphism.

## Results

- `FunctorialCone.transportHom_intertwining`: for `a : E(H X) ⟶ H X`, `c : T(H X) ⟶ H' X'`,
  `g : X' ⟶ Y'` and `a' : E'(H' Y') ⟶ H' Y'` with
  `E'(c) ≫ E'(H' g) ≫ a' = q ≫ T(a) ≫ c ≫ H' g`, the transported maps satisfy
  `E'(c̃) ≫ E'(g̃) ≫ ã' = q ≫ T(ã) ≫ c̃ ≫ g̃`, where `c̃`, `ã`, `ã'` are the transports by `T`, `E`,
  `E'` and `g̃` the transported map of `g`. The proof applies
  `FunctorialCone.map_transportHom_comp_transportHom_comp_transportMap` with the natural
  transformation `q.inv` and cancels `q.hom ≫ q.inv`.
- `FunctorialCone.transportHom_intertwining_ofTriangleFunctor`: the same statement for the
  functorial cones `ofTriangleFunctor Tri …` and `ofTriangleFunctor Tri' …` of functors to
  triangles (module `Langlands.CategoryTheory.FunctorialConeOfTriangle`), with `c` the third
  component of an exchange `ex : Tri ⋙ T.mapTriangle ⟶ LT ⋙ Tri'` at `X`, `g : LT X ⟶ Y'`, and the
  maps of the target cone written as third components `(Tri'.map g).hom₃`. It is
  `transportHom_intertwining` read through the definition of `ofTriangleFunctor`.

The category, shift and `CommShift` instances are implicit binders, so that an application takes
them from the given triangle functors and functors instead of synthesizing them.

## Source

Internal to the Library: functorial cones replace the non-functorial choice of cones in a
triangulated category, and this module records that their transported maps keep intertwining
relations. It serves the comparison of vanishing cycles as Galois modules along a map of charts
(Laumon 1987, Lemme (2.4.2.1), printed p. 162; the cone construction of the vanishing cycles is
SGA 7 XIII (1.4.2), printed pp. 97–98).
