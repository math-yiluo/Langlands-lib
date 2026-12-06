# Twisting the transported triangles of a functorial cone

Let `T : C ⥤ Triangle D` be a functor to distinguished triangles of a
pretriangulated category `D`, with identifications `e₁ : T ⋙ π₁ ≅ F` and
`e₂ : T ⋙ π₂ ≅ G` of its first two vertices compatible with a natural
transformation `α : F ⟶ G`, and let `H = FunctorialCone.ofTriangleFunctor`
be the resulting functorial cone of `α`. Let
`F X ⟶ G X ⟶ Z X ⟶ F X[1]` be a family of distinguished triangles on the
morphisms `α.app X` (hypothesis `hd`), and let `E : D ⥤ D` commute with the
shift. This file twists the triangles `Z` by `E`:

* `invOrZero g`: the inverse of `g` if `g` is an isomorphism and `0`
  otherwise (`invOrZero_eq`, `isIso_invOrZero`). It lets the twist be defined
  without an invertibility hypothesis.
* `FunctorialCone.ofTriangleFunctorTwist T e₁ e₂ h hT hd E d g : Z X₀ ⟶ E(Z X)`,
  for a morphism of triangles `d : E(T X) ⟶ T X'` and a map `g : X₀ ⟶ X'`:
  the transported map `H.transportMap hd g : Z X₀ ⟶ Z X'` followed by
  `invOrZero` of the transported third component
  `H.transportHom hd H hd E d.hom₃ : E(Z X) ⟶ Z X'`.
* `FunctorialCone.ofTriangleFunctorConj`: `d` conjugated by the isomorphisms
  `ofTriangleFunctorTriangleIso` between `T` and the triangles of `H`, with
  its components (`ofTriangleFunctorConj_hom₁`, `_hom₂`, `_hom₃`).
* `FunctorialCone.isIso_transportMap_of_isIso`: the transported map of an
  isomorphism is an isomorphism.
* `FunctorialCone.isIso_ofTriangleFunctorTwist_and_exists`: suppose that the
  image `E(T X)` is distinguished and that the first two components of `d`
  are identified through `e₁`, `e₂` with isomorphisms
  `m₁ : E(F X) ≅ F X'` and `m₂ : E(G X) ≅ G X'`
  (`d.hom₁ ≫ e₁ = E(e₁) ≫ m₁` and likewise for `m₂`). Then for every
  isomorphism `g : X₀ ⟶ X'` the twist is an isomorphism, and it is the third
  component of a morphism of triangles from `F X₀ ⟶ G X₀ ⟶ Z X₀ ⟶ F X₀[1]` to
  the image under `E` of the triangle of `X`, with first two components
  `F g ≫ m₁⁻¹` and `G g ≫ m₂⁻¹`.

This is an internal categorical construction. The vanishing cycles of
SGA 7 XIII (2.1.2.4), printed p. 100, are the third vertex of the
specialization triangle. In the Library's application to strict charts
(module `Langlands.Correspondence.Laumon.VanishingBaseLineTwist`), `E` is the
right tensor product with `Li^* W` for a complex `W` from the base field, `T`
is the functorial cone triangle of specialization, and its third vertex is
transported to the chosen vanishing cycles.

## Proof

The conjugate `d' = ofTriangleFunctorConj d` has first two components `m₁`
and `m₂` (unfold the definition and cancel `e₁`, `e₂`), so `d.hom₁` and
`d.hom₂` are isomorphisms, hence so is `d.hom₃` by the five lemma for
morphisms of distinguished triangles (`isIso₃_of_isIso₁₂`), and so is its
transport (`FunctorialCone.isIso_transportHom`). The Library lemmas
`FunctorialCone.exists_triangleHom_transportMap` and
`FunctorialCone.exists_mapTriangle_hom_transportHom` give morphisms of
triangles `a` (from the triangle of `X₀` to that of `X'`, third component
the transported map of `g`) and `b` (from the image under `E` of the
triangle of `X` to that of `X'`, components `m₁`, `m₂` and the transported
`d.hom₃`). All components of `b` are isomorphisms, and the required
morphism is `a` followed by the inverse of `b` (`Triangle.isoMk`). Its
components are computed with `IsIso.inv_eq_of_hom_inv_id`, and on the third
one `invOrZero_eq` identifies `invOrZero` with the inverse.
