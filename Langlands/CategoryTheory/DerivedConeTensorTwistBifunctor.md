# Tensor twists along a functor with a tensor comparison

Module `Langlands.CategoryTheory.DerivedConeTensorTwistBifunctor`, namespace
`Langlands.DerivedTensorCone`. It imports
`Langlands.CategoryTheory.DerivedConeTensorTwistCoefficient`.

The module `DerivedConeTensorTwistCoefficient` compares the twists
`tensorTwist` of two derived cone systems along a functor `L` between their
target categories, given maps `m A : L(A ⊗ Λ Y) ⟶ L(A) ⊗ L(Λ Y)` natural in
`A`. This module specializes that comparison to the case where the maps `m`
are the components of a natural transformation of bifunctors, such as the
tensor comparison of a monoidal functor. It also proves three elementary
identities between composites of morphisms, tensor products of morphisms and
third components of triangle morphisms. They are the shapes in which the
hypotheses of the comparison are assembled from known identities when the
twists are compared along a change of coefficients.

## Three identities

* `comp_tensorHom_comp_eq_of_eq`: in a monoidal category, let
  `a : T ⟶ T'`, `b : T' ⟶ S₁ ⊗ S₂`, `p : T ⟶ P`, `e₁ : P ⟶ Q`,
  `e₂ : Q ⟶ Fx ⊗ Fy`, `e₃ : Q ⟶ R`, `e : P ⟶ R`, `d' : R ⟶ Fx ⊗ Fy'`,
  `v₁ : Fx ⟶ S₁`, `v₂ : Fy ⟶ S₂`, `u₁ : S₁ ⟶ Fx`, `u₂ : S₂ ⟶ Fy` and
  `g : Fy ⟶ Fy'`. Suppose that
  - `H : a ≫ b = p ≫ e₁ ≫ e₂ ≫ (v₁ ⊗ v₂)`;
  - `h₁ : v₁ ≫ u₁ = 𝟙` and `h₂ : v₂ ≫ u₂ = 𝟙`;
  - `hm : e = e₁ ≫ e₃`;
  - `hn : e₃ ≫ d' = e₂ ≫ (Fx ◁ g)`.

  Then `a ≫ b ≫ (u₁ ⊗ (u₂ ≫ g)) = p ≫ e ≫ d'`.
* `map_hom₃_comp_app_hom₃_comp_eq`: let `L : D ⥤ D'` be a functor between
  categories with shifts by `ℤ` that commutes with the shifts, and let
  `T : C ⥤ Triangle D`, `E : C ⥤ C'` and `T' : C' ⥤ Triangle D'` be functors
  with a natural transformation `η : T ⋙ L.mapTriangle ⟶ E ⋙ T'`. Let
  `g : x₀ ⟶ y` in `C`, and let `c₁ : E y ⟶ y₁`, `c₂ : y₁ ⟶ y'`,
  `c₀₁ : E x₀ ⟶ x₁`, `c₀₂ : x₁ ⟶ x₀'` and `g' : x₀' ⟶ y'` in `C'`. If
  `E(g) ≫ c₁ ≫ c₂ = c₀₁ ≫ c₀₂ ≫ g'`, then
  `L(T(g)₃) ≫ η(y)₃ ≫ T'(c₁ ≫ c₂)₃ = (η(x₀)₃ ≫ T'(c₀₁ ≫ c₀₂)₃) ≫ T'(g')₃`,
  where `(-)₃` is the third component of a morphism of triangles.
* `comp_tensorHom_comp_comp_eq`: in a monoidal category, let
  `m : A ⟶ P₁ ⊗ P₂`, `x : P₁ ⟶ Q₁`, `y : P₂ ⟶ Q₂`, `x' : Q₁ ⟶ Q₁'`,
  `y' : Q₂ ⟶ Q₂'`, `d₁ : Q₁ ⊗ Q₂ ⟶ R₁`, `d₂ : Q₁' ⊗ Q₂' ⟶ R₃`,
  `e : A ⟶ E₁`, `f : E₁ ⟶ R₀`, `t₁ : R₀ ⟶ R₁`, `t₂ : R₁ ⟶ R₃` and
  `t : R₀ ⟶ R₃`. If `hM : e ≫ f ≫ t₁ = m ≫ (x ⊗ y) ≫ d₁`,
  `hN : (x' ⊗ y') ≫ d₂ = d₁ ≫ t₂` and `ht : t = t₁ ≫ t₂`, then
  `m ≫ ((x ≫ x') ⊗ (y ≫ y')) ≫ d₂ = e ≫ f ≫ t`.

## The comparison for a bifunctor transformation

The setting is that of `tensorTwist_coefficient` in the module
`DerivedConeTensorTwistCoefficient`, twice. On the first side, `τ : F ⟶ G` is
a natural transformation of additive functors `C ⥤ D` between Grothendieck
abelian closed braided monoidal categories with derived categories and
functorial flat resolutions, `T = DerivedCone.derivedConeTriangle τ`,
`Λ : D(C) ⥤ D(D)`, `θ : sourceBifunctor τ Λ ⟶ targetBifunctor τ`, and the
identifications `e₁`, `e₂`, `hα` and the distinguished triangles `hd` define
the twist `tensorTwist e₁ e₂ hα hd θ X Y g : Z X₀ ⟶ Z X ⊗ Λ(Y)` for
`g : X₀ ⟶ X ⊗ Y`. On the second side the same data are `τ₂`, `T₂`, `Λ₂`,
`θ₂`, `e₁₂`, `e₂₂`, `hα₂` and `hd₂`. For a functor `L : D(D) ⥤ D(D₂)`, `t_b`
denotes the map transported from a map `b` of third vertices
(`FunctorialCone.transportHom` of the functorial cones
`FunctorialCone.ofTriangleFunctor T e₁ e₂ hα` and
`FunctorialCone.ofTriangleFunctor T₂ e₁₂ e₂₂ hα₂`).

* `tensorTwist_coefficient_tensorIso θ θ₂ X Y g X' Y' g' L ψ s a₀ a a' hg hd' hθ hθ₂`:
  let `ψ` be a natural transformation from the bifunctor
  `(A, B) ↦ L(A ⊗ B)` (`(Functor.postcompose₂.obj L).obj (curriedTensor _)`)
  to the bifunctor `(A, B) ↦ L(A) ⊗ L(B)`
  (`(((Functor.whiskeringLeft₂ _).obj L).obj L).obj (curriedTensor _)`). Let
  `s : L(Λ Y) ⟶ Λ₂ Y'`, and let `a₀`, `a`, `a'` be maps from `L` of the third
  vertices of `T` at `X₀`, `X` and `X ⊗ Y` to the third vertices of `T₂` at
  `X₀'`, `X'` and `X' ⊗ Y'`. Suppose that
  - `hg : L(T(g)₃) ≫ a' = a₀ ≫ T₂(g')₃`;
  - `hd' : ψ(T(X)₃, Λ Y) ≫ (a ⊗ s) ≫ θ₂(X', Y')₃ = L(θ(X, Y)₃) ≫ a'`;
  - the third components `θ(X, Y)₃` and `θ₂(X', Y')₃` are isomorphisms
    (`hθ`, `hθ₂`).

  Then
  `L(tensorTwist … θ X Y g) ≫ ψ(Z X, Λ Y) ≫ (t_a ⊗ s) = t_{a₀} ≫ tensorTwist … θ₂ X' Y' g'`.

These results are internal and are not stated in the literature. They serve
the coefficient-ring compatibility of the twists of vanishing cycles by
complexes from the base field (module
`Langlands.Correspondence.Laumon.VanishingBaseLineCoefficientTwist`). There `L`
is the derived extension of scalars along a map of coefficient rings, `ψ` is
its tensor comparison `derivedExtendScalarsTensorIso`, and the maps `a` are
coefficient comparisons of the cones of specialization. SGA 7 II, Exposé XIII
(2.1.2.4), p. 100, is the source of the specialization triangle, whose third
vertex is the complex of vanishing cycles.

## Proof

`comp_tensorHom_comp_eq_of_eq` rewrites the left side with `H` and `hm`, then
simplifies with `tensorHom_comp_tensorHom`, `h₁`, `h₂`, `id_tensorHom` and
`hn`.

`map_hom₃_comp_app_hom₃_comp_eq` takes the third component of the naturality
square of `η` at `g`, rewrites with it, merges the two maps of `T'` into
`T'(E(g) ≫ c₁ ≫ c₂)`, substitutes the hypothesis and splits again with
`Functor.map_comp` and `Pretriangulated.comp_hom₃`.

`comp_tensorHom_comp_comp_eq` rewrites `t` by `ht`, splits the tensor product
of composites with `tensorHom_comp_tensorHom`, uses `hN` and then `hM`.

`tensorTwist_coefficient_tensorIso` is `tensorTwist_coefficient` for
`m A = ψ(A, Λ Y)`; the naturality of `m` in `A` is that of `ψ`
(`NatTrans.congr_app` of `ψ.naturality`).
