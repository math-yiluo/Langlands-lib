# Proof of the natural proper exchange of vanishing cycles on strict charts

`vanishingCyclesNaturalProperExchange` proves
`VanishingCyclesNaturalProperExchangeStatement` (module
`Langlands.Correspondence.Laumon.VanishingCyclesNaturalProperExchange`). That
statement is a coherent form of the exchange of SGA 7 XIII (2.1.7.1) between
vanishing cycles and the direct image along a map of strict charts.

## Construction

Let `π : X₁ ⟶ X₂` be a morphism of charts over `Spec A`, with strict-chart map
`c` and special-fibre map `cₛ`.

- On each chart, the system of maps `Sᵢ` is the one given by
  `exists_isSystem_strictChartConeSystem`. Its maps and arithmetic actions are
  transported from the functorial cones of specialization. That theorem needs
  `StrictTraitGenericPointsWeaklyEtaleStatement`, supplied by the Library
  theorem `strictTraitGenericPointsWeaklyEtale`.
- At each coefficient ring `Λ`, the third component `t K` is the third vertex
  of `chosenChartPushforwardExchange Λ ι π hπ h K`. This is the right mate of
  the pullback exchange of the specialization cones, transported to the chosen
  vanishing-cycles triangles.

## The three laws of `IsNaturalVanishingCyclesProperExchange`

1. The exchange of the two leading components of the specialization square is
   `isVanishingCyclesProperExchange_chosenChartPushforwardExchange` (module
   `Langlands.Correspondence.Laumon.ChartConePushforwardExchange`).
2. Naturality in `K` is `chosenChartPushforwardExchange_naturality` (module
   `Langlands.Correspondence.Laumon.ChartConePushforwardNaturality`). It is
   stated for the transported maps. The lemma `comp_eq_comp_map_of_eq` replaces
   them by the maps of `S₁` and `S₂`, using the transport formulas of
   `exists_isSystem_strictChartConeSystem`.
3. Galois equivariance is `chosenChartPushforwardExchange_galois` (module
   `Langlands.Correspondence.Laumon.ChartConeGaloisAssembly`), applied with the
   transport formulas for the maps of `S₂` and the actions of `S₁` and `S₂`.

The statement assumes that `strictChartMap ι π hπ` is proper. The proof does
not use this assumption: the exchange is constructed as a right mate for every
map of strict charts.

## Supporting modules

The proof uses these modules, in dependency order:

- `Langlands.CategoryTheory.DerivedMateComputation`
- `Langlands.CategoryTheory.TriangleExchangeRight`
- `Langlands.CategoryTheory.MateCube`
- `Langlands.Correspondence.Laumon.ChartPullbackConeExchange`
- `Langlands.Correspondence.Laumon.ChartPullbackConeExchangeComp`
- `Langlands.Correspondence.Laumon.ChartConePushforwardExchange`
- `Langlands.Correspondence.Laumon.ChartConePushforwardNaturality`
- `Langlands.Correspondence.Laumon.ChartConeSystemExists`
- `Langlands.Correspondence.Laumon.ChartConeGaloisCube`
- `Langlands.Correspondence.Laumon.ChartConePushforwardGalois`
- `Langlands.Correspondence.Laumon.ChartConeGaloisAssembly`

The Galois law comes from three steps:

1. The Galois cube of the pullback exchange (`strictChartConeGaloisCube`),
   obtained from the composition law `chartPullbackConeExchange_comp_hom₃`.
2. Its right mate (`strictChartConePushforwardGalois`, through `mate_cube`).
3. The intertwining of the cone actions (`strictChartConeGaloisChase`),
   transported to the chosen triangles.
