# Morphisms out of derived functors of complexes in degree zero

Let `F : C₁ ⥤ C₂` be an exact additive functor of abelian categories, where `C₁` carries the
monoidal and flat-resolution structure with which weil-conjectures builds the total left derived
functor `F.leftDerivedFunctor : D(C₁) ⥤ D(C₂)`. For an object `A` of `C₁` write `A[0]` for the
complex concentrated in degree zero, viewed in the derived category through the homotopy
category (`Qh.obj (quotient.obj (single.obj A))`).

## The comparison morphism

For `φ : F A ⟶ B` the module defines

`leftDerivedSingleHom F φ : L(F)(A[0]) ⟶ B[0]`

as the counit `F.leftDerivedFunctorCounit` of the left derived functor at `A[0]`, followed by the
image under `Qh` of `F.mapHomotopyCategorySingleHom φ`, the morphism `F(A[0]) ⟶ B[0]` of the
homotopy category induced by `φ` in degree zero (weil-conjectures). For exact `F` the counit is
invertible (weil-conjectures instance `isIso_leftDerivedFunctorCounit`), so
`leftDerivedSingleHom F (𝟙 _)` is the identification `L(F)(A[0]) ≅ (F A)[0]`, and
`leftDerivedSingleHom F φ` is this identification followed by `φ[0]`.

## Its calculus

* `leftDerivedSingleHom_comp`: composing with `v[0]` for `v : B ⟶ B'` gives
  `leftDerivedSingleHom F (φ ≫ v)`. The proof unfolds the definition and uses functoriality of
  `Qh`, of the homotopy category quotient and of `single`.
* `map_single_comp_leftDerivedSingleHom`: precomposing `leftDerivedSingleHom F ψ` with
  `L(F)(w[0])` for `w : A ⟶ A'` gives `leftDerivedSingleHom F (F w ≫ ψ)`. The proof uses the
  naturality of the counit, the weil-conjectures formulas
  `mapHomotopyCategoryFactors_hom_app_eq_id` and `mapHomotopyCategory_map_quotient_map`, and the
  naturality of the comparison `singleMapHomologicalComplex` between `F` applied termwise to
  `single` and `single` of `F` (Mathlib).
* `isIso_leftDerivedSingleHom`: if `φ` is an isomorphism, so is `leftDerivedSingleHom F φ`,
  because the counit and `mapHomotopyCategorySingleHom φ` are.

## Factorizations of the functor

Let `e : F ≅ G ⋙ H` with `F`, `G`, `H` exact, and let
`Functor.leftDerivedFunctorFactorIso e : L(F) ≅ L(G) ⋙ L(H)` be the induced isomorphism of
weil-conjectures.

* `leftDerivedFunctorFactorIso_hom_app_leftDerivedSingleHom`: for `φ : G A ⟶ B` and
  `ψ : H B ⟶ D`, the component of `leftDerivedFunctorFactorIso e` at `A[0]`, followed by
  `L(H)(leftDerivedSingleHom G φ)` and `leftDerivedSingleHom H ψ`, is
  `leftDerivedSingleHom F (e_A ≫ H φ ≫ ψ)`. The proof combines
  `mapHomotopyCategorySingleHom_comp`, the naturality of the counit of `L(H)`
  (`leftDerivedFunctorCounit_naturality`) and the counit formula
  `leftDerivedFunctorFactorIso_hom_app_comp_counit` of weil-conjectures.
* `leftDerivedFunctorFactorIso_inv_app_single`: let `u : U[0] ⟶ L(G)(A[0])` satisfy
  `u ≫ leftDerivedSingleHom G (𝟙 _) = w[0]` for some `w : U ⟶ G A`. Then
  `L(H) u`, followed by the inverse of `leftDerivedFunctorFactorIso e` at `A[0]` and by
  `leftDerivedSingleHom F (𝟙 _)`, equals `leftDerivedSingleHom H (H w ≫ e⁻¹_A)`. The proof
  applies the previous formula with `φ = 𝟙` and `ψ = e⁻¹_A` to rewrite the inverse
  component followed by `leftDerivedSingleHom F (𝟙 _)` as
  `L(H)(leftDerivedSingleHom G (𝟙 _)) ≫ leftDerivedSingleHom H e⁻¹_A`, then uses the hypothesis
  on `u` and `map_single_comp_leftDerivedSingleHom`.

These statements are standard properties of derived functors of exact functors (the derived
functor of an exact functor is computed termwise, compatibly with composition); the module
records them for the explicit counit construction of weil-conjectures at commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`.
