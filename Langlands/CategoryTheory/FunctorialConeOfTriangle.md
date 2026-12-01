# Functorial cones from functors to distinguished triangles

The module `Langlands.CategoryTheory.FunctorialConeOfTriangle` gives a way to build a functorial
cone (`Langlands.CategoryTheory.FunctorialCone`) of a natural transformation `α : F ⟶ G` of
functors `C ⥤ D` to a pretriangulated category `D`: from a functor to the triangles of `D` whose
values are distinguished and whose first two vertices are identified with `F` and `G`. Everything
in the module is proved.

## Statement

Let `T : C ⥤ Triangle D` be a functor, with natural isomorphisms `e₁ : T ⋙ π₁ ≅ F` and
`e₂ : T ⋙ π₂ ≅ G` of its first and second vertices (`Triangle.π₁`, `Triangle.π₂`) such that the
first morphisms of the triangles `T X` correspond to `α`:

`whiskerLeft T π₁Toπ₂ ≫ e₂.hom = e₁.hom ≫ α` (hypothesis `h`).

- `FunctorialCone.ofTriangleFunctorIso T e₁ e₂ h X`: the triangle
  `F X ⟶ G X ⟶ (T X).obj₃ ⟶ F X[1]` with first morphism `α.app X`, second morphism
  `e₂⁻¹` followed by the second morphism of `T X`, and third morphism the third morphism of `T X`
  followed by `e₁[1]`, is isomorphic to `T X`. The isomorphism has components `e₁⁻¹`, `e₂⁻¹` and
  the identity of `(T X).obj₃`.
- `FunctorialCone.ofTriangleFunctor T e₁ e₂ h hT`: if every `T X` is distinguished (`hT`), these
  triangles form a functorial cone of `α`. Its functor of third vertices is `T ⋙ π₃`, its second
  morphism is `e₂.inv ≫ whiskerLeft T π₂Toπ₃` and its third morphism is
  `whiskerLeft T π₃Toπ₁ ≫ whiskerRight e₁.hom [1]`; the triangles are distinguished because they
  are isomorphic to the triangles `T X`.
- `FunctorialCone.ofTriangleFunctorTriangleIso T e₁ e₂ h hT X`: the same isomorphism, from the
  triangle `(ofTriangleFunctor T e₁ e₂ h hT).triangle X` of the functorial cone to `T X`. The
  lemmas `ofTriangleFunctorTriangleIso_hom_hom₁`, `…_hom_hom₂`, `…_hom_hom₃` and the three for the
  inverse give its components: `e₁.inv.app X`, `e₂.inv.app X`, `𝟙`, and `e₁.hom.app X`,
  `e₂.hom.app X`, `𝟙`.

## Proof

The three squares of `ofTriangleFunctorIso` commute for these reasons. The first is the hypothesis
`h` at `X`, rewritten with the inverses of `e₁` and `e₂` (private lemma `comm_aux₁`). The second
is the definition of the second morphism. The third holds because `e₁.hom` followed by `e₁.inv`
is the identity, after applying the shift functor (private lemma `comm_aux₃`).

## Use

A morphism of triangles `T X ⟶ T' X'` between the values of two such functors gives, by
conjugation with `ofTriangleFunctorTriangleIso`, a morphism between the triangles of the two
functorial cones with the same third component, and with first two components conjugated by
`e₁`, `e₂`. The module `Langlands.CategoryTheory.DerivedConeTriangle` uses `ofTriangleFunctor` for
the derived cone triangle of a natural transformation of additive functors.
