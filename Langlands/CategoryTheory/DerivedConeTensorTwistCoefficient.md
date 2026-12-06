# Twists of derived cone triangles along a functor between two cone systems

Module `Langlands.CategoryTheory.DerivedConeTensorTwistCoefficient`. It
imports `Langlands.CategoryTheory.DerivedConeTensorTwistIntertwining`.

The module `DerivedConeTensorTwistIntertwining` compares the twist of one
cone system with itself along an endofunctor. This module compares twists of
two different cone systems along a functor between their target categories.
That is the situation of a change of coefficients, where the two cone systems
live over different coefficient rings.

## Functorial cones

Namespace `Langlands.CategoryTheory.FunctorialCone`. Let `α : F ⟶ G` and
`α' : F' ⟶ G'` be natural transformations of functors `C ⥤ D` and
`C' ⥤ D'` into pretriangulated categories. Let `F X ⟶ G X ⟶ Z X ⟶ F X[1]`
and `F' Y ⟶ G' Y ⟶ Z' Y ⟶ F' Y[1]` be distinguished triangles (hypotheses
`hd`, `hd'`). Let `H`, `H'` be functorial cones of `α`, `α'`. For a functor `K`
and a map `b : K(H X) ⟶ H' Y` of third vertices, `H.transportHom hd H' hd' K b`
is the map `K(Z X) ⟶ Z' Y` obtained by transporting `b` along the
identifications of the third vertices. `H.transportMap hd g : Z X₀ ⟶ Z X'` is
the map induced by `g : X₀ ⟶ X'`. `invOrZero` is the inverse of a map when it
is an isomorphism, and zero otherwise.

* `transportMap_comp_invOrZero_coefficient H H' E E' L η δ δ' g g' a₀ a a' hg hδ`:
  let `E : D ⥤ D`, `E' : D' ⥤ D'` and `L : D ⥤ D'` be functors with a natural
  transformation `η : E ⋙ L ⟶ L ⋙ E'`. Let `δ : E(H X) ⟶ H X'` and
  `δ' : E'(H' Y) ⟶ H' Y'` be isomorphisms, and let `g : X₀ ⟶ X'` and
  `g' : Y₀ ⟶ Y'` be maps. Let `a₀`, `a`, `a'` be maps `L(H -) ⟶ H'(-)` at
  `(X₀, Y₀)`, `(X, Y)` and `(X', Y')`. Suppose that
  - `hg : L(H g) ≫ a' = a₀ ≫ H'(g')`;
  - `hδ : η ≫ E'(a) ≫ δ' = L(δ) ≫ a'`.

  Write `t_b` for `H.transportHom hd H' hd' L b`. Then
  `L(transportMap g ≫ invOrZero(transport δ)) ≫ η_{Z X} ≫ E'(t_a)`
  equals `t_{a₀} ≫ transportMap g' ≫ invOrZero(transport δ')`.

## Derived cone triangles

Namespace `Langlands.DerivedTensorCone`. The setting is that of the module
`DerivedConeTensorTwistIntertwining`, twice. On the first side, `τ : F ⟶ G` is
a natural transformation of additive functors `C ⥤ D` between Grothendieck
abelian closed braided monoidal categories with derived categories and
functorial flat resolutions, `T = DerivedCone.derivedConeTriangle τ`,
`Λ : D(C) ⥤ D(D)`, and `θ : sourceBifunctor τ Λ ⟶ targetBifunctor τ`. The
identifications `e₁`, `e₂`, `hα` and the distinguished triangles `hd` define the
twist `tensorTwist e₁ e₂ hα hd θ X Y g : Z X₀ ⟶ Z X ⊗ Λ(Y)` for
`g : X₀ ⟶ X ⊗ Y`. On the second side the same data are `τ₂ : F₂ ⟶ G₂`,
`C₂ ⥤ D₂`, `T₂`, `Λ₂`, `θ₂`, `e₁₂`, `e₂₂`, `hα₂` and `hd₂`, with twist
`tensorTwist e₁₂ e₂₂ hα₂ hd₂ θ₂ X' Y' g'`. The functorial cones
`FunctorialCone.ofTriangleFunctor T e₁ e₂ hα` and
`FunctorialCone.ofTriangleFunctor T₂ e₁₂ e₂₂ hα₂` have the third vertices of
`T` and `T₂`. `t_b` is the transported map of `b` along a functor
`L : D(D) ⥤ D(D₂)` between them.

* `tensorRightCoefficient L M m hm s`: for a functor `L : D ⥤ D₂` between
  monoidal categories, maps `m A : L(A ⊗ M) ⟶ L(A) ⊗ N` natural in `A`
  (hypothesis `hm`) and `s : N ⟶ M'`, this is the natural transformation
  `L(- ⊗ M) ⟶ L(-) ⊗ M'` with components `m A ≫ L(A) ◁ s`.
* `tensorTwist_coefficient θ θ₂ X Y g X' Y' g' L m hm s a₀ a a' hg hd' hθ hθ₂`:
  let `L : D(D) ⥤ D(D₂)` and let `m A : L(A ⊗ Λ Y) ⟶ L(A) ⊗ N` be natural in
  `A`. Let `s : N ⟶ Λ₂ Y'`. Let `a₀`, `a`, `a'` be maps from `L` of the third
  vertices of `T` at `X₀`, `X` and `X ⊗ Y` to the third vertices of `T₂` at
  `X₀'`, `X'` and `X' ⊗ Y'`. Write `θ₃` and `θ₂₃` for the third components
  of `θ` at `(X, Y)` and of `θ₂` at `(X', Y')`. Suppose that
  - `hg : L(T(g)₃) ≫ a' = a₀ ≫ T₂(g')₃`;
  - `hd' : m ≫ (a ⊗ s) ≫ θ₂₃ = L(θ₃) ≫ a'`;
  - `θ₃` and `θ₂₃` are isomorphisms (`hθ`, `hθ₂`).

  Then
  `L(tensorTwist … θ X Y g) ≫ m (Z X) ≫ (t_a ⊗ s) = t_{a₀} ≫ tensorTwist … θ₂ X' Y' g'`.

These results are internal and are not stated in the literature. They are
bookkeeping toward the coefficient-ring compatibility
`IsVanishingBaseLineTwistCoefficient` (module
`Langlands.Correspondence.Laumon.LocalFourierBaseChange`) of the twists of
vanishing cycles by complexes from the base field. There `L` is a change of
coefficients, `m` is its tensor comparison and the maps `a` are coefficient
comparisons of the cones of specialization. SGA 7 II, Exposé XIII
(2.1.2.4), p. 100, is the source of the specialization triangle, whose third
vertex is the complex of vanishing cycles.

## Proof

`transportMap_comp_invOrZero_coefficient` proves two facts. The first is
`η ≫ E'(t_a) ≫ t'_{δ'} = L(t_δ) ≫ t_{a'}`. It comes from unfolding
`transportHom`, cancelling the identifications of the third vertices
(`Iso.inv_hom_id`), and applying the naturality of `η` and `hδ`. The second is
the naturality of transport, `H.transportHom_naturality` applied to `hg`. The
transported `δ` and `δ'` are isomorphisms (`isIso_transportHom`), so
`invOrZero` is the inverse (`invOrZero_eq`). Composing the first fact with the
inverse of `t'_{δ'}` and rewriting with the second fact gives the claim.

`tensorTwist_coefficient` applies `transportMap_comp_invOrZero_coefficient`
with `E = - ⊗ Λ(Y)`, `E' = - ⊗ Λ₂(Y')`, `η = tensorRightCoefficient L (Λ Y) m hm s`,
and with `δ`, `δ'` the third components of `tensorTriangleApp θ X Y` and
`tensorTriangleApp θ₂ X' Y'`. The hypothesis `hd'` is put in the required form
by unfolding `tensorRightCoefficient_app` and `tensorHom_def'`.
`tensorTwist` is defined as `FunctorialCone.ofTriangleFunctorTwist` for
`E = - ⊗ Λ(Y)` and `δ = (tensorTriangleApp θ X Y).hom₃`, which unfolds to the
twist `transportMap g ≫ invOrZero(…)`. The conclusion follows after rewriting
`tensorRightCoefficient_app` and `tensorHom_def'`.
