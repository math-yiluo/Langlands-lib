# Intertwining of twists of transported triangles

Module `Langlands.CategoryTheory.FunctorialConeTwistIntertwining`, namespace
`Langlands.CategoryTheory.FunctorialCone`. It imports
`Langlands.CategoryTheory.FunctorialConeTwist`.

Let `H` be a functorial cone of `α : F ⟶ G` in a pretriangulated category
`D`, and let `F X ⟶ G X ⟶ Z X ⟶ F X[1]` be a family of distinguished
triangles on the morphisms `α.app X` (hypothesis `hd`). Maps between the
third vertices `H X` of the cone are transported to the vertices `Z X` by
the Library's `FunctorialCone.transportHom` and `FunctorialCone.transportMap`.
Let `E, L : D ⥤ D` be functors with a natural transformation
`η : E ⋙ L ⟶ L ⋙ E`. This file shows that the twists of the module
`FunctorialConeTwist` carry maps of the form `L(H Y) ⟶ H Y` (for instance an
action of an automorphism) to the corresponding maps on the twisted vertices.

* `transportMap_comp_invOrZero_intertwining H E L η δ g a₀ a a' hg hd'`: let
  `δ : E(H X) ⟶ H X'` be an isomorphism, `g : X₀ ⟶ X'` a map and
  `a₀`, `a`, `a'` maps `L(H Y) ⟶ H Y` at `Y = X₀, X, X'`. Suppose that
  `H g` intertwines `a₀` with `a'` (`hg : L(H g) ≫ a' = a₀ ≫ H g`) and that
  `δ` intertwines `η ≫ E(a)` with `a'`
  (`hd' : η ≫ E(a) ≫ δ = L(δ) ≫ a'`). Then the transported map of `g`,
  followed by `invOrZero` of the transported `δ`, intertwines the transported
  map of `a₀` with `η` followed by `E` of the transported map of `a`:

  `L(t_g ≫ invOrZero t_δ) ≫ η ≫ E(t_a) = t_{a₀} ≫ t_g ≫ invOrZero t_δ`.

* `ofTriangleFunctorTwist_intertwining`: the same statement for the
  functorial cone `H = FunctorialCone.ofTriangleFunctor T e₁ e₂ h hT` of a
  functor `T : C ⥤ Triangle D` to distinguished triangles and a morphism of
  triangles `d : E(T X) ⟶ T X'` whose third component is an isomorphism:
  if `H g` intertwines `a₀` with `a'` and `d.hom₃` intertwines `η ≫ E(a)`
  with `a'`, then the twist `ofTriangleFunctorTwist T e₁ e₂ h hT hd E d g`
  intertwines the transported maps of `a₀` and `a`.

This is an internal categorical lemma. In the Library's application to
strict charts (module
`Langlands.Correspondence.Laumon.VanishingBaseLineGaloisTwist`), `E` is the
right tensor product with `Li^* W`, `L` is the derived pullback along the
automorphism of the strict special fibre induced by a Galois automorphism,
and the maps `a` are the arithmetic actions on the cones of specialization;
the lemma then says that the twist of vanishing cycles commutes with the
arithmetic action.

## Proof

Write `t_δ`, `t_a`, … for the transported maps. Conjugating `hd'` by the
isomorphisms `thirdIso` between `H X`, `H X'` and `Z X`, `Z X'` (and using the
naturality of `η` at `thirdIso`) gives
`η ≫ E(t_a) ≫ t_δ = L(t_δ) ≫ t_{a'}`. The Library lemma
`FunctorialCone.transportHom_naturality` turns `hg` into
`L(t_g) ≫ t_{a'} = t_{a₀} ≫ t_g`. Since `t_δ` is an isomorphism
(`FunctorialCone.isIso_transportHom`), `invOrZero t_δ` is its inverse
(`invOrZero_eq`); solving the first equation for `η ≫ E(t_a)` and inserting
the second gives the statement. The version for `ofTriangleFunctor` is the
first lemma with `δ = d.hom₃`, since `ofTriangleFunctorTwist` is by
definition `t_g ≫ invOrZero t_{d.hom₃}`.
