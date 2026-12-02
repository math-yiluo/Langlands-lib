# Exact functors on localized complexes

Let `P : C ⥤ D` be an additive exact functor of abelian categories with derived
categories. Write `Q` and `Qh` for the localizations of cochain complexes and of
the homotopy categories. Suppose that a functor `LP : D(C) ⥤ D(D)` comes with an
isomorphism `e : LP ≅ P.mapDerivedCategory` and an isomorphism
`α : Qh ⋙ LP ≅ P.mapHomotopyCategory ⋙ Qh`. Assume that `α` is the composite of
`Qh` whiskered with `e` and the homotopy-category factorization of
`P.mapDerivedCategory`.

`Langlands.DerivedCone.objQIso_hom_eq` identifies the map
`LP (Q K) ⟶ Q (P K)` in `objQIso P LP α K` with the component of `e` at `Q K`
followed by the factorization of `P.mapDerivedCategory` on complexes. The proof
expands `objQIso` using `DerivedCategory.quotientCompQhIso` and transports the
component of `e` across that isomorphism by naturality. The exact functor
factorization is from weil-conjectures'
`WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor`.
