# Derived pro-étale pullbacks on complexes

For a scheme morphism `f : X ⟶ Y` and a commutative condensed coefficient ring
`Λ`, pullback of pro-étale module objects is exact. The isomorphism
`leftDerivedUpperStarObjQIso Λ f K` identifies `Lf^* (Q K)` with `Q (f^* K)` for
every cochain complex `K`. Here `Q` is localization to the derived category,
and `f^* K` applies pullback in each degree. The isomorphism uses the counit of
the total left derived functor. Its component formula
`leftDerivedUpperStarObjQIso_hom` follows from `objQIso_hom_eq` and
weil-conjectures' comparison between the total left derived functor and the
exact functor on derived categories.

`leftDerivedUpperStarComp_hom_app_Q` identifies the derived composition
comparison for `f ≫ g` with the image of the termwise pullback comparison
`upperStarComp Λ f g`. The proof uses the natural transformation and
composition comparisons of `mapDerivedCategory`. The lemma
`leftDerivedUpperStar_eqToHom_app_Q` compares transport along an equality of
scheme morphisms with `upperStarCongr` on complexes by equality induction.
`pullbackSquareComparison_hom_app_Q` combines these formulas for an arbitrary
commutative square. It expands the pullback comparison on each side as the
inverse of one composition isomorphism, an equality transport and the other
composition isomorphism.
