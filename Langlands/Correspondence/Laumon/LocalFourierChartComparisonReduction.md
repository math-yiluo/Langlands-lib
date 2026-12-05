# The local Fourier chart comparison from the shift comparison of vanishing cycles

Module `Langlands.Correspondence.Laumon.LocalFourierChartComparisonReduction`. The theorem
`localFourierChartComparison_of_shift` derives `LocalFourierChartComparisonStatement`
(module `Langlands.Correspondence.Laumon.LocalFourierComparison`), Laumon's Lemme (2.4.2.1),
printed p. 162, in universe `u`, from `ChartVanishingShiftStatement` (module
`Langlands.Correspondence.Laumon.ChartVanishingShiftStatement`). It is a conditional theorem: this
file takes the shift statement as a hypothesis and does not prove it. All other inputs are
theorems of the Library.

The statement asks, for every finite field `k`, prime `ℓ ≠ char k`, additive character `ψ` and
phase `φ`, for the weak étaleness of the map of charts `T ×_k T' → X_φ`, for compatible systems of
maps on the chosen vanishing cycles of the global chart and of the local chart, for a natural
identification of the kernels, and for each input `K` for an exchange `t` of vanishing-cycles
triangles; for each representative of a lisse `V`, a shift comparison `θ` must make the
comparison `t.hom₃ ≫ T.map(strict kernel identification) ≫ θ` an isomorphism intertwining the
arithmetic actions. In Laumon's proof this is the base change of vanishing cycles along the
(ind-)étale map of charts, combined with the identification of the kernels; the formal proof
makes each of these maps explicit and checks the compatibility with the Galois actions on the
strict special fibre.

## The compatible systems

`chartConeSystemOf f` is the system of functorial specialization cones `chartConeSystem` of a
strict chart `f : X ⟶ Spec A` over `ι : A →+* endStrictRing k`, with the weakly étale generic
points of the strict trait and the coefficient comparisons `chartConeCoefficient`.

`chartVanishingSystem f : VanishingCyclesMaps ι f` takes the maps, the arithmetic actions and the
coefficient comparisons on the chosen vanishing cycles from
`VanishingCyclesConeSystem.toMaps` of this cone system, that is, transported from the cones to the
chosen vanishing-cycles triangles `chartVanishingTriangle`. Its generic-fibre comparison at `K` is
the third component of a morphism, chosen by `Classical.choose`, from the chosen
vanishing-cycles triangle to the algebraic one with first component the identity and second
component the nearby-cycles comparison (`exists_chartVanishingTriangle_hom_algebraic`, with the
specialization square of `nearbyGenericFibreComparison_spec`).

`chartVanishingSystem_isSystem` proves `IsSystem`: functoriality, equivariance and coefficient
compatibility are `toMaps_isFunctorial`, `toMaps_isEquivariant` (with
`chartConeSystem_isEquivariant`) and `toMaps_isCoefficientCompatible` (with
`chartConeSystem_isCoefficientCompatible`); the generic compatibility follows from these three by
`VanishingCyclesMaps.isGenericCompatible_of`, the generic comparison being the third component of
such a morphism of triangles.

`localFourierChartSystem k` is `chartVanishingSystem` of the local chart `localFourierChart k`,
as an element of `LocalFourierSystem k`. The global system of the statement is
`chartVanishingSystem (φ.globalChart k)`.

## Auxiliary results

- `VanishingCyclesMaps.isIso_map`: the maps of a functorial system send
  isomorphisms to isomorphisms (the map of the inverse is an inverse).
- `localFourierComparison_chase`: a diagram chase in an arbitrary pair of categories. For functors
  `F : D ⥤ D`, `G : C ⥤ D`, `H : C ⥤ C`, an isomorphism `q : G ⋙ F ≅ H ⋙ G` and a composite
  `x ≫ t ≫ θ` with `x = x'` and `t = t₁ ≫ t₂ ≫ t₃`, an exchange square for `x' ≫ t₁`, a naturality
  square for `t₂` and a shift square for `t₃ ≫ θ` paste to the square of `x ≫ t ≫ θ`. The proof
  is `subst`, `simp` with `Functor.map_comp` and `Category.assoc`, and rewriting by the three
  squares.
- `localFourierStrictKernelIso_eq`: the identification `localFourierStrictKernelIso` on the strict
  local chart is the composite of three factors: the pullback comparison
  `strictChartMapPullbackHom` of the map of strict charts, the pullback along the projection of
  the strict local chart of the kernel identification followed by the kernel map of `d` shifted
  by `[2]`, and the shift compatibility of that pullback. The definition is the composite of four
  morphisms, of which the first two make up `strictChartMapPullbackHom`, associated to the right;
  the proof unfolds both definitions and applies `assoc_kernel_congr`.
- `isIso_localFourierChartComparison`: if `d`, the third component of `t` and `θ` are invertible,
  then so is the comparison, since the strict kernel identification is a composite of
  isomorphisms and the system's map preserves isomorphisms.

## The comparison for one input

`exists_localFourierChartComparison` takes the shift statement, a kernel identification `bc`, an
input `K`, an invertible `d : R(K)[-1] ⟶ Y` and an exchange `t` whose third component is
`chartVanishingMapExchange` of the strict global kernel. Applied to the trait kernel of `Y` and
`n = 2`, the shift statement gives `θ` with `IsChartVanishingShift` and the action square. The
third component of `t` is invertible by `isIso_chartVanishingMapExchange`, so the comparison is
invertible by `isIso_localFourierChartComparison`.

For the equivariance at `σ`, the commutative square of the statement is
`(strictChartSpecialGaloisSquare …).flip`. The equation is `localFourierComparison_chase` with
`F` and `H` the pullbacks along the Galois automorphisms of the local and global strict special
fibres, `G` the pullback along the map of strict special fibres, `q` the pullback comparison of
the square, and

- `x = t.hom₃`, `x' = chartVanishingMapExchange …`;
- `t = T.map (localFourierStrictKernelIso …)` split into the maps of the three factors of
  `localFourierStrictKernelIso_eq` by functoriality of the local system;
- the exchange square `chartVanishingMapExchange_galois` (transported Galois equivariance of the
  exchange along the map of charts);
- the naturality square `toMaps_act_naturality` of the action for the pulled-back kernel map;
- the action square of `θ` from the shift statement.

The lemma is applied with `hkapply` (module `Langlands.Tactic.KernelCongr`): the hypotheses and
the conclusion of the chase are converted to the instantiated premises and to the goal by
explicit heterogeneous congruence, since the kernel's own conversion between the two
presentations of these derived-category terms is too costly. The declaration is checked with
`maxHeartbeats 1000000`.

## The main theorem

`localFourierChartComparison_of_shift` (checked with `maxHeartbeats 400000`): for given
`k, ℓ, ψ, φ`,

- the map of charts is weakly étale by `weaklyEtale_localFourierGlobalChartMap`;
- the systems are `chartVanishingSystem (φ.globalChart k)` and `localFourierChartSystem k`;
- the kernel identification is an element of the nonempty type given by
  `localFourierKernelIdentification`;
- for an input `K`, `exists_chartVanishingTriangle_mapExchange` gives a morphism of triangles `t`
  whose first two components are those prescribed by `IsLocalFourierChartExchange` and whose
  third component is `chartVanishingMapExchange`, invertible by
  `isIso_chartVanishingMapExchange`. The type of this morphism, as the lemma produces it, writes
  the base of the global chart differently from `LocalFourierChartExchange`. The two types are
  definitionally equal; their equation `hT` is proved by `kexact`, `t` is transported along it by
  `cast`, and the three conditions of `IsLocalFourierChartExchange` and the value of the third
  component are carried over by `kexact`;
- for a lisse `V` and a representative `e`, `exists_localFourierChartComparison` with
  `d = (e.shiftedSourceIso ℓ).hom` gives `θ` and the remaining clauses. The local strict kernel of
  `V` is the strict pullback of the trait kernel of `Y`, the zero extension along `j₀` of
  `localFourierInput ℓ V`, since `localFourierKernel` is
  the zero extension followed by `localFourierTraitKernel` (`localFourierKernel_eq`, by `rfl`).

## Sources

Gérard Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil*, Publ. Math. IHÉS 65 (1987), (2.4.1)–(2.4.2) and Lemme (2.4.2.1), printed p. 162.
Pierre Deligne, *Le formalisme des cycles évanescents*, SGA 7 II, Exposé XIII, (1.4.2)–(1.4.2.2),
printed pp. 97–98: the vanishing cycles as the cone of the equivariant specialization map, the
model of the functorial specialization cones used here.
