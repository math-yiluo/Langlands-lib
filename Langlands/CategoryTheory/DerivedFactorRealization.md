# Derived factor isomorphisms on complexes

For additive exact functors and an isomorphism `e : A ≅ B ⋙ B'`,
`leftDerivedFunctorFactorIso_hom_app_Q` identifies the derived
factorization on the image of a complex. The abelian source and
intermediate categories have the monoidal K-flat and functorial flat
resolution hypotheses of the weil-conjectures total left derived
functor. These include the countable coproduct, exactness and tensor
preservation assumptions for the total tensor product of complexes.
After the counits and the
quotient comparison, its component is the image of the termwise
isomorphism. The proof uses the pinned weil-conjectures factorization
equation on homotopy-category objects.
`eqToHom_leftDerivedFunctor_app_Q` gives the corresponding formula for
transport along an equality of functors.

`squareRealization` combines those formulas for a comparison of
composites given by two factor isomorphisms and an equality between
their source functors. `fstRealization_of_factorIso` and
`jRealization_of_factorIso` package its two applications to the
comparison data of `DerivedUnitConeExchange`. They use the displayed
formulas for both the derived and the levelwise comparison maps.
`unitCompat_derivedAdjunction` and `counitCompat_derivedAdjunction`
obtain the adjunction compatibility equations directly from
`Adjunction.derivedη_fac_app` and `Adjunction.derivedε_fac_app` for the
derived adjunction of weil-conjectures. The source of the additive
left adjoint has the same monoidal K-flat and functorial flat
resolution hypotheses. The left adjoint is exact and preserves K-flat
quasi-isomorphisms. Its target admits K-injective resolutions, and the
right adjoint is additive.
