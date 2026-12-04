# The weakly étale exchange of the chosen vanishing-cycles triangles

Module `Langlands.Correspondence.Laumon.ChartVanishingMapExchange`.

## Setting

`u : X₁ ⟶ X₂` is a weakly étale map over `Spec A` with `hu : u ≫ f₂ = f₁`, `sT` and `sm` are the
induced maps of strict charts and of special fibres, and
`h : StrictTraitGenericPointsWeaklyEtaleStatement` (proved in the Library by
`strictTraitGenericPointsWeaklyEtale`). `chartVanishingTriangle Λ f K` (module
`Langlands.Correspondence.Laumon.VanishingCycles`) is the chosen distinguished triangle
`Li^* K ⟶ Ψ(K) ⟶ Φ(K) ⟶` on the specialization map, and `chartSpecializationCone Λ f h` the
functorial specialization cone of the strict chart (module
`Langlands.Correspondence.Laumon.ChartSpecializationCone`).

## Results

- `chartVanishingMapExchange Λ ι u hu h K : L(sm)^* Φ(K) ⟶ Φ(L(sT)^* K)`: the transport
  (`FunctorialCone.transportHom` along `L(sm)^*`) of the third component of the cone exchange
  `chartMapExchange` (module `Langlands.Correspondence.Laumon.ChartConeMapExchange`) to the chosen
  vanishing cycles.
- `exists_chartVanishingTriangle_mapExchange`: a morphism of triangles from `L(sm)^*` of the chosen
  triangle of `K` to the chosen triangle of `L(sT)^* K` with first component the pullback
  comparison of the special fibres (`pullbackSquareComparison` of `commSq_i` of
  `traitNearbyModelMap ι u hu`), second component the pullback exchange of nearby cycles of
  `traitNearbyModelMap ι u hu`, and third component `chartVanishingMapExchange`. It is
  `FunctorialCone.exists_mapTriangle_hom_transportHom` applied to `chartMapTriangle` (module
  `Langlands.Correspondence.Laumon.ChartConeMapTriangle`), with `chartMapTriangle_hom₁`,
  `chartMapTriangle_hom₂` and `chartMapTriangle_hom₃`. These are the first two components that
  `IsLocalFourierChartExchange` (module `Langlands.Correspondence.Laumon.LocalFourierComparison`)
  prescribes for the maps of local Fourier charts.
- `isIso_chartVanishingMapExchange`: the third component is an isomorphism, as the conjugate of the
  invertible third component of `chartMapTriangle` (`isIso_chartMapTriangle_hom₃`).
- `chartVanishingMapExchange_galois`: for a complex `B` on `X₂` and `σ` fixing `ι`, with `s₁`, `s₂`
  the Galois automorphisms of the special fibres, `q` the pullback comparison of the square
  `sm ≫ s₂ = s₁ ≫ sm`, and the transported maps and actions of the chosen vanishing cycles
  (`transportMap` of `strictChartMapPullbackHom Λ ι u hu B : L(sT)^* B^nr ⟶ (Lu^* B)^nr`, and
  `transportHom` of the actions `(chartActTriangle …).hom₃`, which are the maps and actions of
  `VanishingCyclesConeSystem.toMaps` for the system `chartConeSystem`):

  `L(s₁)^* (Φ-exchange) ≫ L(s₁)^* Φ(g) ≫ act₁(Lu^* B) = q ≫ L(sm)^* act₂(B) ≫ Φ-exchange ≫ Φ(g)`.

  The proof replaces `pullbackSquareComparison` by a variable with `generalize_app` (module
  `Langlands.Correspondence.Laumon.VanishingCyclesMapsReduction`) in the goal and in
  `chartMapExchange_hom₃_galois` (module `Langlands.Correspondence.Laumon.ChartConeMapEquivariance`),
  and applies `FunctorialCone.transportHom_intertwining_ofTriangleFunctor` (module
  `Langlands.CategoryTheory.FunctorialConeIntertwining`) to the triangle functors
  `chartConeTriangle` that define the two specialization cones.

## Source

In SGA 7 XIII (1.4.2)–(1.4.2.2), printed pp. 97–98, the vanishing cycles are the cone of the
equivariant specialization map. In the strict-chart model, an element `σ` of the Galois group of
the generic field whose restriction fixes `ι` acts through the compatible automorphisms of the
geometric generic fibre, the strict chart and its special fibre (`traitNearbyModelGalois`); the
geometric generic fibre carries the inertia action, so this action is not determined by the
automorphisms of the strict trait alone. Laumon 1987, Lemme (2.4.2.1), printed p. 162, compares the
vanishing cycles along the weakly étale map of local Fourier charts compatibly with these
actions; this module provides the exchange and its Galois compatibility on the chosen vanishing
cycles for any weakly étale map of charts, before the identification of kernels and shifts.
