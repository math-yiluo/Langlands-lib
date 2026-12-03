# Computing comparisons of exact functors on complexes

Let `F ⋙ s ≅ t ⋙ F'` be a square of additive exact functors between
abelian categories with derived categories. Suppose that `LF` and
`LF'` are identified with the levelwise functors `D(F)` and `D(F')`.
`exactSquareTransport` gives the square
`LF ⋙ D(s) ≅ D(t) ⋙ LF'` using the identifications and
`Functor.mapDerivedCategorySquareIso` from weil-conjectures.

For comparison isomorphisms on the homotopy categories that agree
with these identifications and the factorizations of `D(F)` and
`D(F')`, `fstRealization_exactSquareTransport` proves
`FstRealization` for the transported square. The proof uses
`objQIso_hom_eq` to compute the two identifications on complexes,
then applies naturality and the levelwise square formula
`Functor.mapDerivedCategorySquareIso_hom_app_Q_obj`.
