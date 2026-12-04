# Galois equivariance of the weakly étale exchange of specialization cones

Module `Langlands.Correspondence.Laumon.ChartConeMapEquivariance`.

## Setting

Let `u : X₁ ⟶ X₂` be a map over `Spec A` with `hu : u ≫ f₂ = f₁`, and write `sT`, `sm` for the
induced maps of strict charts and of special fibres, `gᵢ = strictChartGalois fᵢ σ hσ` and
`sᵢ = strictChartSpecialGalois fᵢ σ hσ` for the Galois automorphisms of a `σ` fixing `ι`,
`chartConeTriangle Λ fᵢ` for the specialization-cone triangle functor of the strict chart of `Xᵢ`
(module `Langlands.Correspondence.Laumon.ChartSpecializationCone`), and
`chartActTriangle Λ fᵢ h B σ hσ` (module `Langlands.Correspondence.Laumon.ChartConeActionLaws`)
for the morphism of cone triangles of the action of `σ` on the cone of `B^nr`. Its third
component is the action `chartAct Λ fᵢ B σ hσ` on the third vertex, the action of the system
`chartConeSystem`.

## Results

- `strictChartMapPullbackHom Λ ι u hu B : L(sT)^* B^nr ⟶ (Lu^* B)^nr`, for a complex `B` on `X₂`:
  the inverse composition isomorphism of `sT ≫ proj₂ = proj₁ ≫ u` followed by the composition
  isomorphism of `proj₁ ≫ u`. The same two maps open `localFourierStrictKernelIso` (module
  `Langlands.Correspondence.Laumon.LocalFourierComparison`).
- `chartMapExchange_hom₃_galois`: for `u` weakly étale, writing `Θ` for the third component of
  `(chartMapExchange Λ ι u hu).app B^nr` (module `Langlands.Correspondence.Laumon.ChartConeMapExchange`)
  followed by the third component of the cone map `(chartConeTriangle Λ f₁).map` of
  `strictChartMapPullbackHom`,

  `L(s₁)^* Θ ≫ (chartActTriangle Λ f₁ h (Lu^* B) σ hσ).hom₃ = q ≫ L(sm)^* (chartActTriangle Λ f₂ h B σ hσ).hom₃ ≫ Θ`,

  where `q` is the pullback comparison of the square `sm ≫ s₂ = s₁ ≫ sm`
  (`strictChartSpecialGaloisSquare`, flipped). Both sides are written with `L(s₁)^*` applied
  separately to the two factors of `Θ`.

## Proof of the main theorem

The composite morphism of chart models `X₁^nr ⟶ X₂^nr` given by `g₁ ≫ sT = sT ≫ g₂` factors in
two ways. `genMapExchange_comp_hom₃` (module `Langlands.Correspondence.Laumon.ChartConeMapExchange`)
applied to both factorizations expresses the third component `El` of the exchange along the
composite in terms of the exchange along `u` and the Galois exchange `chartGaloisExchange` of
either chart; the Galois automorphisms are isomorphisms on the total spaces, hence weakly étale.
`chartActTriangle_hom₃_eq_galoisExchange` rewrites both actions as `chartGaloisExchange` followed by
the cone map of the identification `L(gᵢ)^* B^nr ⟶ B^nr`. The naturality of
`chartGaloisExchange Λ f₁ σ hσ` in `strictChartMapPullbackHom` and of `chartMapExchange` in the
identification `L(g₂)^* B^nr ⟶ B^nr` move the identifications of pullbacks past the exchanges.
`compOfEq_input_galois` (module `Langlands.Correspondence.Laumon.DerivedPullbackGaloisCoherence`)
identifies the two resulting composites of identifications, transferred to the third vertices by
`triangle_map_comp_hom₃`, and `pullbackSquareComparison_hom_app_comp_compOfEq_inv` (module
`Langlands.Correspondence.Laumon.DerivedPullbackCoherence`) relates `q` to the two composition
isomorphisms of the special-fibre square. The abstract chase `action_chase` assembles these facts.

## Source

The vanishing cycles are the cone of the specialization map (SGA 7 XIII (1.4.2) and (1.4.2.2),
printed pp. 97–98), and the arithmetic action on them comes from the Galois automorphisms of the
strict trait. Laumon 1987, Lemme (2.4.2.1), printed p. 162, compares the vanishing cycles along
the map of local Fourier charts compatibly with these actions; this module proves that
compatibility for the cone exchange along any weakly étale map of charts, before the
identification of kernels and shifts specific to the local Fourier charts.
