# The specialization cones under strict chart base change

Let `r : A₀ →+* A₁` be a ring map, `f : X ⟶ Spec A₀`, and
`ι₀ : A₀ →+* endStrictRing k`, `ι₁ : A₁ →+* endStrictRing k` with
`ι₁ ∘ r = ι₀`. `Langlands.Correspondence.Laumon.StrictTraitBaseChange`
identifies the strict chart of `f` along `ι₀` with the strict chart of the
base change `chartBaseChangeMap r f` along `ι₁`. The identification is
`strictChartBaseChangeIso`, packaged as the map of nearby-cycles models
`strictChartBaseChangeModelHom`. That file also compares, for a complex `B`
on `X`, the special restrictions and the nearby cycles of the two strict
inputs. These comparisons are `strictChartBaseChangeSpecialRestriction` and
`strictChartBaseChangeNearby`.
`strictChartBaseChangeSpecialization_proof` shows that they are
isomorphisms. This file extends the comparison to the whole specialization
cone triangle `i^*B ⟶ i^*Rj_*j^*B ⟶ cone` of
`Langlands.Correspondence.Laumon.ChartSpecializationCone`. Its third
vertex is the complex of vanishing cycles. The classical counterpart is
the base change map of nearby cycles (SGA 7 II, Exposé XIII, (2.1.7.2),
printed p. 101), here along an isomorphism of strict charts, extended to
the cone of the specialization map.

The instance `isIso_strictChartBaseChangeModelHom_total` records that the
map of total spaces is an isomorphism, the hom of
`strictChartBaseChangeIso`. `isIso_strictChartBaseChangeGeneric` says the
same for the map of geometric generic fibres. It is a base change of
`strictChartBaseChangeStrictGeneric`, which is again a base change of
that isomorphism.

`strictChartBaseChangeExchange` is `chartChangeExchange` from
`Langlands.Correspondence.Laumon.ChartConeChange`, applied to the two
squares of `strictChartBaseChangeModelHom`. It goes from the cone triangle
`chartConeTriangle` of the first chart, pulled back along the map of
special fibres, to the cone triangle of the second chart precomposed with
the pullback along the map of total spaces. `strictChartBaseChangeExchange_hom₁` identifies
its first component with the pullback comparison of the `i`-square.
`strictChartBaseChangeExchange_hom₂` identifies its second component with
the pullback exchange `NearbyCyclesModel.Hom.pullbackExchange`, given the
weak étaleness hypothesis `StrictTraitGenericPointsWeaklyEtaleStatement`.
The two are related by `strictChartBaseChangePullbackExchange_eq`: the
pullback exchange is the derived exchange of the targets of the units built
from the two pullback comparisons. It uses that the comparison of the
generic square is the inverse of the comparison of its flip.

`strictChartBaseChangeConeTriangle` is the morphism of triangles
`FunctorialCone.exchangeTriangle₂`. It goes from the pullback, along the map
of special fibres, of the specialization cone triangle of the strict input of
`B` to the specialization cone triangle of the strict input of the pullback
of `B` to the changed chart. The exchange is followed by the identification
`strictChartBaseChangeInputIso` of the two strict inputs.
`strictChartBaseChangeConeTriangle_hom₁` and
`strictChartBaseChangeConeTriangle_hom₂` say that its first two components
are exactly `strictChartBaseChangeSpecialRestriction` and
`strictChartBaseChangeNearby`. The proofs unfold both sides to composites of
pullback comparisons. They replace the comparisons by variables
(`generalize_app` from
`Langlands.Correspondence.Laumon.VanishingCyclesMapsReduction`) before the
final `rfl`. Comparing the unfolded composites directly does not terminate
in the kernel. `isIso_strictChartBaseChangeConeTriangle_hom₃` deduces that
the third component, the comparison of vanishing cycles, is an isomorphism.
Both triangles are distinguished and the first two components are
isomorphisms by `strictChartBaseChangeSpecialization_proof`.
