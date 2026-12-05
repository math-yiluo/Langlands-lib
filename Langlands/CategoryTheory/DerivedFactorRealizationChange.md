# Realization of square comparisons between four categories

`Langlands.CategoryTheory.DerivedFactorRealization` proves
`fstRealization_of_factorIso` and `jRealization_of_factorIso` for squares
between two categories whose two parallel sides are the same functor, as
for an endomorphism of one chart. This file states the same two results
for a square of exact functors between four abelian categories
`C₁`, `C₂`, `C₃`, `C₄`. Each of `C₁`, `C₂`, `C₃` has the monoidal K-flat and
functorial flat resolution hypotheses of the weil-conjectures total left
derived functor.

`fstRealization_of_factorIso₄` concerns functors `i : C₁ ⥤ C₂`,
`s : C₂ ⥤ C₄`, `t : C₁ ⥤ C₃`, `i' : C₃ ⥤ C₄`. Given `e₁ : A₁ ≅ i ⋙ s`,
`e₂ : A₂ ≅ t ⋙ i'` and `A₁ = A₂`, consider the derived comparison
`L(i) ⋙ L(s) ⟶ L(t) ⋙ L(i')` built from the derived factor isomorphisms.
On complexes it is computed by `e₁⁻¹ ≫ eqToHom ≫ e₂`, in the sense of
`FstRealization` from `Langlands.CategoryTheory.DerivedUnitConeExchange`.
`jRealization_of_factorIso₄` gives the same statement for a `j`-square
`t ⋙ j' ⟶ j ⋙ g` in the sense of `JRealization`. Both proofs substitute
the two defining equations and apply `squareRealization`.

Stating the results with four separate category variables lets them apply
by `rfl` to squares of pullbacks along four different schemes. Proving
such instances directly from `squareRealization` makes elaboration time
out.
