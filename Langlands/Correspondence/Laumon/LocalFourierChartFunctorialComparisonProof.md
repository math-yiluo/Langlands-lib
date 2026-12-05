# Laumon's chart comparison for an arbitrary morphism of source complexes

Module `Langlands.Correspondence.Laumon.LocalFourierChartFunctorialComparisonProof`. The theorem
`localFourierChartFunctorialComparison` proves `LocalFourierChartFunctorialComparisonStatement`
(module `Langlands.Correspondence.Laumon.LocalFourierOriginPhaseInputs`) in universe `u`. Its
axioms are `propext`, `Classical.choice` and `Quot.sound`.

## The statement

For every finite field `k`, prime `ℓ ≠ char k`, additive character `ψ` and phase `φ`, the
statement asks for a system `S` of maps on the chosen vanishing cycles of the global chart, a
system `T` on the local chart and a natural identification `bc` of the kernels, with `S` a
system (`IsSystem`). For each input `K` it asks for an exchange `t` of vanishing-cycles triangles
along the map of charts satisfying `IsLocalFourierChartExchange`. For each complex `Y` on the
source trait it asks for a shift comparison `θ` of the local vanishing cycles of the kernel of
`Y` satisfying `IsChartVanishingShift`, such that for every morphism `d : R(K)[-1] ⟶ Y` the
comparison `localFourierChartComparison ℓ ψ φ T bc K d t θ = t.hom₃ ≫ T.map(κ_d) ≫ θ` intertwines
the arithmetic actions (`IsLocalFourierChartEquivariant`). Here `κ_d` is
`localFourierStrictKernelIso ℓ ψ φ bc K d`. This is Laumon 1987, Lemme (2.4.2.1), printed p. 162,
with the identification of the shifted source restriction replaced by an arbitrary morphism `d`,
together with the functoriality of the vanishing cycles, SGA 7 XIII (2.1.1)–(2.1.2), printed
pp. 98–100. The morphism `d` need not be invertible.

## The choices

The data are those of `localFourierChartComparison_of_shift` (module
`Langlands.Correspondence.Laumon.LocalFourierChartComparisonReduction`), which proves the version
of the comparison for invertible `d`:

- `S = chartVanishingSystem (φ.globalChart k)` and `T = localFourierChartSystem k`. These are the
  systems of the chosen vanishing cycles of the functorial specialization cones, and `S` is a
  system by `chartVanishingSystem_isSystem`.
- `bc` comes from `localFourierKernelIdentification` (module
  `Langlands.Correspondence.Laumon.LocalFourierKernelIdentificationProof`).
- `t` is the weakly étale exchange of the chosen vanishing-cycles triangles given by
  `exists_chartVanishingTriangle_mapExchange` (module
  `Langlands.Correspondence.Laumon.ChartVanishingMapExchange`). This uses the weak étaleness of the
  map of charts, `weaklyEtale_localFourierGlobalChartMap`. Its third component is
  `chartVanishingMapExchange` at the strict global kernel, which is invertible by
  `isIso_chartVanishingMapExchange`.
- `θ` is the shift comparison given by `chartVanishingShift` (module
  `Langlands.Correspondence.Laumon.ChartVanishingShiftProof`) for the strict pullback of the kernel
  of `Y` to the local chart and the shift `2`. That theorem gives `IsChartVanishingShift` and the
  compatibility of `θ` with the arithmetic actions.

## The proof

`exists_localFourierChartFunctorialComparison` proves the part of the statement that concerns `Y`
and `d`. It takes `bc`, `K`, `Y` and an exchange `t` whose third component is
`chartVanishingMapExchange` at the strict global kernel. It takes `θ` and its two properties from
`chartVanishingShift`. Then, for every `d` and every Galois element `σ`, it gives the commutative
square `(strictChartSpecialGaloisSquare …).flip` of special fibres and their Galois automorphisms,
and proves the required equation with the diagram chase `localFourierComparison_chase`. The chase
pastes three squares:

- the exchange square `chartVanishingMapExchange_galois`, at the global kernel of `K`;
- the naturality of the action of the cone system of the local chart along
  `(bc.app K).hom ≫ (k_Y(d))[2]`, where `k_Y(d) = (localFourierTraitKernel ℓ ψ φ).map d` is the
  map of local kernels induced by `d`, by `VanishingCyclesConeSystem.toMaps_act_naturality` with
  `chartConeSystem_isEquivariant`;
- the action square of `θ` from `chartVanishingShift`.

The map of `T` at `κ_d` is factored as the composite of the maps of `T` at the three factors of
`κ_d`. These factors are `strictChartMapPullbackHom`, the pullback of
`(bc.app K).hom ≫ (k_Y(d))[2]` along the projection of the strict local chart, and the shift
compatibility of that pullback. The factorization comes from `localFourierStrictKernelIso_eq` and
the functoriality of `T` (`(localFourierChartSystem k).2.1`). None of these squares uses that `d`
is invertible. The chase is applied by the tactic `hkapply` (module `Langlands.Tactic.KernelCongr`),
which assigns the variables of the chase syntactically, so that the kernel compares the hypotheses
with the premises along their common structure.

`localFourierChartFunctorialComparison` chooses `S`, `T`, `bc` and `t` as above. As instantiated,
the type of the exchange produced by `exists_chartVanishingTriangle_mapExchange` writes the base
of the global chart as `endTrait`. The proof identifies this type with `LocalFourierChartExchange`
by `kexact` and transports `t` along the resulting equation of types by `cast`. It then proves
`IsLocalFourierChartExchange` for the transported exchange and the equation for its third
component, both by `kexact` from the properties given by
`exists_chartVanishingTriangle_mapExchange` and `isIso_chartVanishingMapExchange`. For each `Y`
it applies `exists_localFourierChartFunctorialComparison`.

The equivariance proof has `set_option maxHeartbeats 1000000` and the final theorem has
`set_option maxHeartbeats 400000`, as the corresponding theorems of
`LocalFourierChartComparisonReduction` do.
