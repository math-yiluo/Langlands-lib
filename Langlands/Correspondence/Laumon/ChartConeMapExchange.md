# Cone exchanges along morphisms of specialization squares

Module `Langlands.Correspondence.Laumon.ChartConeMapExchange`.

## Two squares

A specialization square is a pair of morphisms `i : S ⟶ T` (special fibre) and `j : G ⟶ T`
(geometric generic fibre) of schemes; `genUnit Λ i j` (module
`Langlands.Correspondence.Laumon.ChartConeAction`) is the unit of `j^* ⊣ j_*` followed by `i^*`,
and `derivedConeTriangle (genUnit Λ i j)` its functorial cone triangle on the derived category of
`T`, computed on K-injective representatives. Its first two vertices are the right derived functors
of `i^*` and of `i^* ∘ j_* ∘ j^*` (`derivedConeTriangleπ₁Iso`, `derivedConeTriangleπ₂Iso`), and its
third vertex is `Φ'(K)`. The first vertex is identified with `Li^* K` (`unitConeπ₁Iso`, module
`Langlands.CategoryTheory.DerivedUnitCone`). When `j^*` preserves K-injective complexes, for
instance when `j` is weakly étale, the second vertex is identified with `Li^* Rj_* Lj^* K`
(`unitConeπ₂Iso`); without that hypothesis the module makes no such identification.

For two squares `(i₁, j₁)` on `T₁` and `(i₂, j₂)` on `T₂` and maps `fT : T₂ ⟶ T₁`,
`fS : S₂ ⟶ S₁`, `fG : G₂ ⟶ G₁` with commutative squares `sqi : i₂ ≫ fT = fS ≫ i₁` and
`sqj : fG ≫ j₁ = j₂ ≫ fT`, and `fT` weakly étale (so that `fT^*` preserves K-injective
complexes):

- `genMapExchange Λ i₁ j₁ i₂ j₂ sqi sqj : derivedConeTriangle (genUnit Λ i₁ j₁) ⋙ L(fS)^*.mapTriangle
  ⟶ L(fT)^* ⋙ derivedConeTriangle (genUnit Λ i₂ j₂)` is `derivedConeTriangleExchange` (module
  `Langlands.CategoryTheory.DerivedConeExchange`) of the underived comparison
  `upperStarSquareComparison Λ sqi` and the exchange `unitExchangeSnd` of the two units built from
  the comparisons of `sqi` and `sqj`. It generalizes `genExchange`, which is the case of one square
  and its automorphisms.
- `genMapExchange_hom₁`: under the identifications `unitConeπ₁Iso` of the first vertices with
  `Li₁^*` and `Li₂^*`, the first component is the derived pullback comparison
  `pullbackSquareComparison Λ sqi`.
- `genMapExchange_hom₂`: if `j₁`, `j₂` and `fG` are weakly étale, then under the identifications
  `unitConeπ₂Iso` of the second vertices, the second component is the derived exchange of the
  targets of the units `derivedUnitExchangeSnd` built from `pullbackSquareComparison Λ sqi` and
  `pullbackSquareComparison Λ sqj`.

Both identifications follow from `unitConeExchange_hom₁` and `unitConeExchange_hom₂` (module
`Langlands.CategoryTheory.DerivedUnitConeExchange`), with the realizations of the square
comparisons supplied by `fstRealization_of_factorIso₂` and `jRealization_of_factorIso₂` (module
`Langlands.CategoryTheory.DerivedFactorRealizationTwo`), since the two closed immersions differ.

## Three squares

For three squares `(iₐ, jₐ)` on `Tₐ`, `a = 0, 1, 2`, and composable morphisms `h : (1) ⟶ (0)`,
`k : (2) ⟶ (1)` with composite `l` (`kT ≫ hT = lT`, `kS ≫ hS = lS`, `kG ≫ hG = lG`), all three
total maps weakly étale:

- `upperStarSquareComparison_paste_vert₂` is the pasting law of the underived comparisons of the
  `i`-squares, from weil-conjectures's `upperStarSquareComparison_paste` applied to the
  transposed squares.
- `genMapExchange_comp_hom₃`: the third component of the exchange along `l`, followed by the cone
  map of `leftDerivedUpperStarCompOfEq` of `kT ≫ hT = lT`, equals the composition isomorphism of
  `kS ≫ hS = lS`, followed by `L(kS)^*` of the third component of the exchange along `h` and the
  third component of the exchange along `k`. It follows from `derivedConeTriangleExchange_comp_hom₃`,
  with the pasting of the `j`-comparisons from weil-conjectures's `upperStarSquareComparison_paste`
  and the pasting of the unit exchanges from `unitExchangeSnd_paste_along` (module
  `Langlands.CategoryTheory.UnitExchangePasting`). It generalizes `genExchange_comp_hom₃`.

## Strict charts

For a map `u : X₁ ⟶ X₂` over `Spec A` with `hu : u ≫ f₂ = f₁`:

- `weaklyEtale_strictChartMap`: if `u` is weakly étale, so is the map of strict charts
  `strictChartMap ι u hu`, its base change (`isPullback_strictChartMap`).
- `weaklyEtale_traitNearbyGenericMap`: then so is the map of geometric generic fibres, a base
  change of the map of strict charts (`isPullback_traitNearbyGenericMap`). The instances
  `weaklyEtale_traitNearbyModelMap_total` and `weaklyEtale_traitNearbyModelMap_generic` record
  both for the fields of the morphism of models `traitNearbyModelMap ι u hu`.
- `traitMapPullbackExchange_eq`: the pullback exchange of nearby cycles of
  `traitNearbyModelMap ι u hu` is `derivedUnitExchangeSnd` of the derived adjunctions of the two
  generic inclusions, built from the comparisons of its `i`- and `j`-squares (the same argument as
  `traitPullbackExchange_eq` for the Galois automorphisms).
- `chartMapExchange Λ ι u hu`, for `u` weakly étale, is `genMapExchange` for the specialization
  squares of the two strict charts and the squares of `traitNearbyModelMap ι u hu`: an exchange
  `chartConeTriangle Λ f₂ ⋙ L(sm)^*.mapTriangle ⟶ L(sT)^* ⋙ chartConeTriangle Λ f₁`, where `sm` and
  `sT` are the maps of special fibres and of strict charts. It is stated with the cone triangles
  `chartConeTriangle` of the functorial specialization cones (module
  `Langlands.Correspondence.Laumon.ChartSpecializationCone`), in the instance context in which those
  cones are built.
- `chartMapExchange_hom₁`: under `chartConeTriangleπ₁Iso`, its first component is the pullback
  comparison of the special fibres.
- `chartMapExchange_hom₂`: under `chartConeTriangleπ₂Iso` (which uses
  `StrictTraitGenericPointsWeaklyEtaleStatement` for the weak étaleness of the generic inclusions),
  its second component is the pullback exchange of nearby cycles of `traitNearbyModelMap ι u hu`.

## Galois automorphisms

For a strict chart `f : X ⟶ Spec A` and `σ` fixing `ι`:

- `chartGaloisExchange Λ f σ hσ` is `genMapExchange` for the squares of the Galois automorphism
  `traitNearbyModelGalois f σ hσ` of the chart model (its total map is an isomorphism, hence weakly
  étale): an exchange `chartConeTriangle Λ f ⋙ L(s_σ)^*.mapTriangle ⟶ L(g_σ)^* ⋙ chartConeTriangle Λ f`.
- `chartActTriangle_hom₃_eq_galoisExchange`: the third component of the action triangle
  `chartActTriangle` (module `Langlands.Correspondence.Laumon.ChartConeActionLaws`) at `B` is the
  third component of `chartGaloisExchange` at `B^nr` followed by the cone map of the identification
  `L(g_σ)^* B^nr ⟶ B^nr` (inverse of `leftDerivedUpperStarCompOfEq` of
  `strictChartGalois_projection`). Both sides are the same term: `chartAct` is `exchangeAct` of
  `genExchange`, which is definitionally this exchange.

## Source

The cone construction of the vanishing cycles is SGA 7 XIII (1.4.2), printed pp. 97–98. The
module supplies the exchange of the specialization cones along a weakly étale map of charts, used
for the comparison of vanishing cycles in Laumon 1987, Lemme (2.4.2.1), printed p. 162.

Weak étaleness of the strict-chart map follows by base change. [Weakly étale chart maps](WeaklyEtaleChartNearbyStalk.md)
