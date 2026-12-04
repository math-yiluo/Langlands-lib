# Realizations of square comparisons between different functors

Module `Langlands.CategoryTheory.DerivedFactorRealizationTwo`.

`FstRealization` and `JRealization` (module `Langlands.CategoryTheory.DerivedUnitConeExchange`)
express that a natural transformation of composites of left derived functors is computed, on the
image of a complex, by a given natural transformation of the underived functors.
`fstRealization_of_factorIso` and `jRealization_of_factorIso` (module
`Langlands.CategoryTheory.DerivedFactorRealization`) establish this for the comparison
`L(i) ⋙ L(s) ≅ L(A₁) = L(A₂) ≅ L(t) ⋙ L(i)` built from factorizations `e₁ : A₁ ≅ i ⋙ s` and
`e₂ : A₂ ≅ t ⋙ i` whose outer functors agree.

This module proves the same two statements when the outer functors may differ:

- `fstRealization_of_factorIso₂`: for `e₁ : A₁ ≅ B₁ ⋙ B₁'`, `e₂ : A₂ ≅ B₂ ⋙ B₂'` and `A₁ = A₂`, the
  comparison `L(B₁) ⋙ L(B₁') ⟶ L(B₂) ⋙ L(B₂')` assembled from
  `Functor.leftDerivedFunctorFactorIso e₁`, the equality and
  `Functor.leftDerivedFunctorFactorIso e₂` realizes `e₁⁻¹ ≫ eqToHom ≫ e₂` in the sense of
  `FstRealization`, with first functors `B₁` and `B₂'` and second functors `B₂` and `B₁'`.
- `jRealization_of_factorIso₂`: the same comparison realizes `e₁⁻¹ ≫ eqToHom ≫ e₂` in the sense of
  `JRealization`, with `j = B₂`, `j' = B₁'`, `t = B₁` and `g = B₂'`.

Both proofs introduce the complex, substitute the two defining equations and apply
`squareRealization` (module `Langlands.CategoryTheory.DerivedFactorRealization`), which holds for
four arbitrary functors. The variables carry the same instance hypotheses as the section
`SquareGen` of that module.

These statements apply to the pullback comparison of a commutative square of schemes
`i' ≫ t = s ≫ i` with two different closed immersions `i` and `i'`, for instance the special
fibres of two strict charts related by a map of charts.
