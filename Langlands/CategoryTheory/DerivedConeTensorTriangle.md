# Components of comparisons of derived cone triangles with tensor products

Let `τ : F ⟶ G` be a natural transformation of additive functors between
Grothendieck abelian closed braided monoidal categories `C` and `D` whose
tensor products are additive in each variable (`MonoidalPreadditive`), with
derived categories and functorial flat resolutions
(`Abelian.HasFunctorialFlatResolution`) on both. Let
`T = DerivedCone.derivedConeTriangle τ` be the functor taking a complex `X`
to the derived cone triangle `RF X ⟶ RG X ⟶ cone ⟶ RF X[1]`, whose first two
vertices are the right derived functors of `F` and `G` (module
`Langlands.CategoryTheory.DerivedConeTriangle`), and let
`Λ : D(C) ⥤ D(D)`. A natural transformation
`θ : sourceBifunctor τ Λ ⟶ targetBifunctor τ` (module
`Langlands.CategoryTheory.DerivedConeTensor`; for instance
`derivedConeTensorHom`) has components `T(X) ⊗ Λ(Y) ⟶ T(X ⊗ Y)`.

* `tensorTriangleApp θ X Y`: this component, with its source written as the
  image of `T(X)` under the triangulated functor `- ⊗ Λ(Y)`, and its
  components (`tensorTriangleApp_hom₁`, `_hom₂`, `_hom₃`, all by `rfl`).

Now let `e₁ : T ⋙ π₁ ≅ F'` and `e₂ : T ⋙ π₂ ≅ G'` identify the first two
vertices of `T` with functors `F'`, `G'`, compatibly with `α : F' ⟶ G'`
(hypothesis `hα`), and let `F' X ⟶ G' X ⟶ Z X ⟶ F' X[1]` be distinguished
triangles on `α.app X` (hypothesis `hd`).

* `tensorTwist e₁ e₂ hα hd θ X Y g : Z X₀ ⟶ Z X ⊗ Λ(Y)`, for
  `g : X₀ ⟶ X ⊗ Y`: the map `FunctorialCone.ofTriangleFunctorTwist`
  (module `Langlands.CategoryTheory.FunctorialConeTwist`) for the functor
  `- ⊗ Λ(Y)` and the morphism of triangles `tensorTriangleApp θ X Y`.
* `isIso_tensorTwist_and_exists`: suppose `g : X₀ ≅ X ⊗ Y` is an isomorphism
  and the first two components of `θ` at `(X, Y)` are identified through
  `e₁`, `e₂` with isomorphisms `m₁ : F' X ⊗ Λ(Y) ≅ F'(X ⊗ Y)` and
  `m₂ : G' X ⊗ Λ(Y) ≅ G'(X ⊗ Y)`. Then `tensorTwist` at `g.hom` is an
  isomorphism. It is also the third component of a morphism of triangles
  from `F' X₀ ⟶ G' X₀ ⟶ Z X₀ ⟶ F' X₀[1]` to the image under `- ⊗ Λ(Y)` of the
  triangle of `X`, with first two components `F' g ≫ m₁⁻¹` and `G' g ≫ m₂⁻¹`.
* `isIso_tensorTwist_and_comm`: under the same hypotheses, the same
  isomorphism statement together with the three commutation equations of
  these components with the arrows of the two triangles, stated without an
  existential quantifier. These equations are what a morphism of triangles
  with prescribed components needs (`Triangle.homMk`). Having them on their
  own lets a morphism of triangles be built with given components in another
  presentation of the same triangles.

This is an internal construction. The Library applies it to the cone
triangles of specialization on strict charts, whose third vertices are the
vanishing cycles of SGA 7 XIII (2.1.2.4), printed p. 100, to twist them by
complexes from the base field (module
`Langlands.Correspondence.Laumon.VanishingBaseLineTwist`).

## Proof

`isIso_tensorTwist_and_exists` is
`FunctorialCone.isIso_ofTriangleFunctorTwist_and_exists` for the functor
`T`, the triangulated functor `- ⊗ Λ(Y)` and the morphism
`tensorTriangleApp θ X Y`. The image of the distinguished triangle `T(X)`
under the triangulated functor `- ⊗ Λ(Y)` is distinguished
(`Functor.map_distinguished`). For `isIso_tensorTwist_and_comm`, take the
morphism `φ` and its component equations from
`isIso_tensorTwist_and_exists`, rewrite the stated components into `φ`'s
components, and use `φ.comm₁`, `φ.comm₂`, `φ.comm₃`.
