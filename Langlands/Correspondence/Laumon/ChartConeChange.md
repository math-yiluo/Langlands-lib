# Exchanges of specialization cones between two charts

Let `i₀ : S₀ ⟶ T₀`, `j₀ : G₀ ⟶ T₀` and `i₁ : S₁ ⟶ T₁`, `j₁ : G₁ ⟶ T₁` be two
pairs of scheme morphisms, and `Λ` a commutative condensed coefficient ring.
Let `gT : T₁ ⟶ T₀`, `gS : S₁ ⟶ S₀`, `gG : G₁ ⟶ G₀` satisfy
`i₁ ≫ gT = gS ≫ i₀` and `gG ≫ j₀ = j₁ ≫ gT`, where `gT` is an isomorphism.
`chartChangeExchange` is the natural morphism from the `L(gS)^*` image of
the derived cone triangle of `genUnit Λ i₀ j₀` to the cone triangle of
`genUnit Λ i₁ j₁` precomposed with `L(gT)^*`. It is built like
`genExchange` in `Langlands.Correspondence.Laumon.ChartConeAction`, with
`derivedConeTriangleExchange` applied to the two pullback comparisons and
the square on the units `unitExchange_comm`. When both pairs are the same,
`genExchange_eq_chartChangeExchange` identifies it with `genExchange`,
by `rfl`.

`fstRealization_upperStarSquareComparison` and
`jRealization_upperStarSquareComparison` say that the derived comparisons of
the `i`- and `j`-squares are computed on complexes by the comparisons of
the underlying pullbacks. They are instances of
`fstRealization_of_factorIso₄` and `jRealization_of_factorIso₄`.
After identification of the first vertices with `Li^*`,
`chartChangeExchange_hom₁` gives the derived pullback comparison of the
`i`-square. If `j₀` and `j₁` are weakly étale and `gG` is an isomorphism,
`chartChangeExchange_hom₂` identifies the second component with the
exchange `derivedUnitExchangeSnd` of the derived adjunctions.
Both follow from `unitConeExchange_hom₁` and `unitConeExchange_hom₂` of
`Langlands.CategoryTheory.DerivedUnitConeExchange`.

`chartChangeExchange_comp_hom₃` is the composition law on third components
for three charts. The maps of squares go from the third chart to the second
and from the second to the first, and their composites are those of a direct
map of squares. The exchange along the composite then agrees with the
composite of the two exchanges, through the isomorphisms
`leftDerivedUpperStarCompOfEq` of composed derived pullbacks. The vertical
pasting of the `i`-comparisons is `upperStarSquareComparison_paste_vert₃`,
deduced from `upperStarSquareComparison_paste` for the flipped squares. The
`j`-comparisons paste by `upperStarSquareComparison_paste` and the unit
exchanges by `unitExchangeSnd_paste₃`. Then
`derivedConeTriangleExchange_comp_hom₃` gives the law.
