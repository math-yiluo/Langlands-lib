# Derived functors and derived units on complexes

Module `Langlands.CategoryTheory.DerivedFunctorOnComplexes`, namespace `Langlands.DerivedCone`.
Everything in the module is proved.

Let `C` and `D` be abelian categories with derived categories, `Q` the localization functors
from cochain complexes and `Qh` those from the homotopy categories.

## A functor computed levelwise

Let `P : C ⥤ D` be an additive functor and `LP : D(C) ⥤ D(D)` a functor with an isomorphism
`α : Qh ⋙ LP ≅ P.mapHomotopyCategory ⋙ Qh`. Examples: `P` exact and `LP` the functor
`P.mapDerivedCategory`, or `LP` the total left derived functor of an exact functor with `α` its
counit (weil-conjectures' `Functor.isIso_leftDerivedFunctorCounit`).

- `objQIso P LP α K : LP (Q K) ≅ Q (P K)` for a complex `K`: the composite of
  `Q K ≅ Qh (quotient K)`, `α` and `Qh (quotient (P K)) ≅ Q (P K)`
  (`DerivedCategory.quotientCompQhIso`); `objQIso_hom` is its formula.
- `objQIso_hom_naturality`: it is natural in morphisms of complexes.
- `objQNatIso P LP α : Q ⋙ LP ≅ P.mapHomologicalComplex ⋙ Q`: the natural isomorphism with these
  components.

## The derived unit

Let `adj : P ⊣ R` be an adjunction of additive functors, where `D` has K-injective resolutions,
`LP` and `α` as above, and `adj' : LP ⊣ R(R)` an adjunction with the total right derived functor
of `R` whose unit satisfies, for every object `X` of the homotopy category,

`adj'.unit (Qh X) ≫ R(R) (α_X) = Qh (η_X) ≫ ρ_{P X}`,

where `η` is the unit of the adjunction induced by `adj` on homotopy categories
(weil-conjectures' `Adjunction.mapHomotopyCategory`) and `ρ` the unit of the right derived
functor (`Functor.rightDerivedFunctorUnit`). The unit of a derived adjunction has this property
(Mathlib's `Adjunction.derivedη_fac_app`).

- `unit_app_Q adj α adj' hη K`: for a complex `K` such that `P K` is K-injective,

  `adj'.unit (Q K) ≫ R(R) (objQIso P LP α K).hom = Q (η_K) ≫ (rightDerivedFunctorObjQIso (P K)).inv`,

  where now `η_K : K ⟶ R (P K)` is the unit of `adj` applied in each degree
  (`Adjunction.mapHomologicalComplex`). In words: on such a complex the derived unit is the image
  of the unit on complexes, once `R(R) (LP (Q K))` is identified with `Q (R (P K))`.

The proof transports the hypothesis along `Q K ≅ Qh (quotient K)` by naturality of the unit of
`adj'` and of `quotientCompQhIso`, and uses that the unit of the adjunction on homotopy
categories at the class of `K` is the class of the unit on complexes
(`Adjunction.mapHomotopyCategory_unit_app_quotient`).
