# Transported maps of isomorphisms and pasting of commutative squares

Let `H` be a functorial cone of a natural transformation `α : F ⟶ G` of functors
into a pretriangulated category (`FunctorialCone` in
`Langlands.CategoryTheory.FunctorialCone`). Let `hd` choose a distinguished
triangle `F X ⟶ G X ⟶ Z X ⟶ (F X)⟦1⟧` on each `α.app X`. The maps
`H.transportMap hd` and `H.transportHom` carry maps between the cone vertices
of `H` to maps between the chosen third vertices `Z X`. This module records
consequences of their functoriality.

- `isIso_transportMap_hom`: the transported map of an isomorphism `g` is an
  isomorphism. Its inverse is the transported map of `g.inv`, by
  `transportMap_comp` and `transportMap_id`.
- `transportMap_map_comp_eq`: a commutative square `a ≫ b = c ≫ d` in a
  category `B` is carried by a functor `P : B ⥤ C` and `H.transportMap hd` to a
  commutative square, again by `transportMap_comp`.
- `app_comp_map_transportHom_comp_transportHom`: take a second functorial cone
  `H'`, endofunctors `E`, `E'` and a functor `T` between the targets. Take
  isomorphisms `u : Q ≅ E ⋙ T` and `u' : Q ≅ T ⋙ E'`. An intertwining relation
  `u ≫ T(a) ≫ c = u' ≫ E'(c) ≫ a'` between maps of cone vertices is carried to
  the same relation between the transported maps. The proof rewrites with
  `map_transportHom_comp_transportHom` and `app_comp_transportHom` of the base
  module.

The second part holds three pasting lemmas for commutative squares. Their
categories are implicit arguments, so they also apply to goals whose category
instances are large terms.

- `comp_comp_eq_of_eq`: two commutative squares paste to a commutative square.
- `comp_comp_comp_eq_of_comm`: a relation `w ≫ x ≫ v = r ≫ F(v) ≫ a'`,
  followed by a map `m` with `F(m) ≫ a = a' ≫ m`, gives the relation of
  `v ≫ m` with `a`.
- `map_comp_app_comp_map_eq`: a commutative square
  `G(m) ≫ t' ≫ s' = t ≫ s ≫ n` is carried by `F₁` and a natural transformation
  `α : F₀ ⟶ G ⋙ F₁` to a commutative square that starts with `F₀(m)`. The proof
  applies `F₁` to the square and uses the naturality of `α`.
  `map_map_comp_app_comp_map_eq` is the same square after two further functors
  `Q` and `R`.
