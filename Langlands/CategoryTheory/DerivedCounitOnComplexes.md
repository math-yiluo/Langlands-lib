# The derived counit on complexes

`Langlands.DerivedCone.counit_app_Q` compares the counit of an adjunction
`P ⊣ R` with the counit of a given derived adjunction
`LP ⊣ R.rightDerivedFunctor`. It assumes an isomorphism comparing `LP`
with the levelwise functor on the homotopy category and the counit
factorization equation there.

For a K-injective complex `J`, the result expresses the derived counit
on `Q J` by the counit on `J`. The identification of the right adjoint
uses `rightDerivedFunctorObjQIso J`, and that of the left adjoint uses
`objQIso`. The proof expands these comparisons, passes to the homotopy
category via `quotientCompQhIso`, uses the given factorization, and
returns to complexes by naturality. This is the counit counterpart of
`unit_app_Q` in `Langlands.CategoryTheory.DerivedFunctorOnComplexes`.
