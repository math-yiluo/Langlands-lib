# Comparison of vanishing-cycles triangles over the two geometric generic fibres

The strict chart has two nearby-cycles models, formed with `Ω_s` and `Ω_a`. The specialization
clause of `NearbyGenericFibreComparisonStatement` gives a commutative square between their
specialization maps, with the identity on the common special fibre and the comparison of nearby
cycles on the second vertex. `exists_chartVanishingTriangle_hom_algebraic` extends this square to
a morphism between the two chosen cone triangles by `exists_triangle_hom_of_comm` and the
fact that both cones are distinguished. `isIso_chartVanishingTriangle_hom_algebraic` applies
`Triangle.isIso_of_isIso₁₂` when the nearby-cycles comparison is invertible. The third component
of such an isomorphism is invertible, giving `VanishingCyclesMaps.isGenericCompatible_isIso`.

`nearbyGenericFibreComparison_naturality` applies `comparison_naturality_of_natTrans` to the
pullback exchange of `algebraicGenericFibreHom` and the isomorphisms `leftDerivedUpperStarId`.
The latter lemma proves naturality by composing the naturality equations of the exchange and
the two identity comparisons.

`Triangle.exists_hom_of_isIso_conj` constructs the conjugate of a triangle morphism as
`ψ₁⁻¹ ≫ θ ≫ ψ₂`, where `ψ₁` is an isomorphism. The first two components are prescribed by
commutative squares. Its variant `Triangle.exists_hom_of_isIso_conj'` substitutes the given
third components of `ψ₁`, `θ` and `ψ₂` into the third square.
`exists_chosenCoconeTriangle_hom_conj` specializes this construction to chosen cones, where the
comparisons have identity first components. `exists_chosenCoconeTriangle_hom_mapTriangle_conj`
also maps the source cone comparison by a functor that commutes with the shift. It uses
preservation of the identity for the first square and the comparison equation for the second.

These constructions use the triangle axioms and the hypotheses of
`NearbyGenericFibreComparisonStatement` in `NearbyGenericFibre`. The specialization comparison
and the two choices of vanishing-cycles triangle are defined in `VanishingCycles` and its
imports.
