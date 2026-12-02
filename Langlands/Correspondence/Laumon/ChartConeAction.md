# Cone exchanges for the pro-étale specialization unit

Let `i : S ⟶ T` and `j : G ⟶ T` be scheme morphisms and `Λ` a commutative
condensed coefficient ring. `genUnit` is the natural transformation
`i^* ⟶ j^* ⋙ j_* ⋙ i^*` induced by the unit of `j^* ⊣ j_*` on module objects.
`genExchange` takes endomorphisms `gS`, `gT`, `gG` with
`i ≫ gT = gS ≫ i` and `gG ≫ j = j ≫ gT`, where `gT` is an isomorphism. It
gives a natural morphism from the `L(gS)^*` image of the derived cone triangle
functor to the cone triangle functor precomposed with `L(gT)^*`.

The two pullback comparisons on module objects give the square on the units
by `unitExchange_comm`. The functor `gT^*` preserves K-injective complexes
because `gT` is an isomorphism. The comparison `upperStarQIso` identifies
derived pullback on any complex with degreewise pullback followed by
localization. Its hom respects integer shifts by the exact-functor comparison
of `DerivedPullbackOnComplexes`. These inputs let `derivedConeTriangleExchange`
descend the square to the derived categories.

After identification of the first vertices with `Li^*`, `genExchange_hom₁`
gives the derived pullback comparison for the `i` square. If `j` is weakly
étale and `gG` is an isomorphism, `genExchange_hom₂` identifies the second
component with `derivedUnitExchangeSnd`. Those hypotheses give preservation
of K-injectives by `j^*` and `gG^*`. The right adjoint `j_*` has the same
preservation property because `j^*` is exact. The proof uses
`unitConeExchange_hom₁` and `unitConeExchange_hom₂` with the realizations of
the derived comparison maps and the derived unit and counit.

`genExchange_comp_hom₃` gives the pasting law on third components for two
such exchanges and a third whose scheme maps are their composites. The
underived pullback comparisons paste by `upperStarSquareComparison_paste`.
The mate comparison on the second vertex pastes by `unitExchangeSnd_paste`.
The pullback composition isomorphisms on derived categories agree on
complexes with the underived ones, so
`derivedConeTriangleExchange_comp_hom₃` gives the result.
