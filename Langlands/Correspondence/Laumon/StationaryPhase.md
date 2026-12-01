# The stationary phase at infinity

The module states Laumon (1987), Proposition (2.3.3.1)(i)–(iii), printed p. 161, for
the compactified arithmetic Fourier transform of `FourierTraitRestriction` with `ℚ̄_ℓ`
coefficients. The proposition is `FourierInfinityStationaryPhaseStatement`, the
statement of the row `StationaryPhase`. The other declarations of the module construct
the chart maps at `∞'`, the comparison of the generic monodromy of the transform at
`∞'` with the vanishing cycles of the kernel, its restriction to the geometric points
of the special fibre, and the transport of stalks between geometric points by the
Galois group of the trait. The module states the result and does not prove it.

## Laumon's statement

Laumon (2.3.1), printed p. 157, fixes a perverse sheaf `K` on `A = 𝔸¹_k`. By his
(1.3.2.3) its Fourier transform `K'` is perverse on `A'`. `U ⊆ A` is the open where `K`
is lisse, `S = A − U` the complementary reduced closed subscheme, and `F'` the lisse
sheaf `𝓗⁻¹(K')|U'` on the open `U' ⊆ A'` where `K'` is lisse. `D ⊃ A` and `D' ⊃ A'`
are the projective lines, and `G_{∞'}` is the Galois group of the generic point `η_{∞'}`
of the henselization `D'_{(∞')}` of `D'` at `∞'`.

- (2.3.3), p. 161. Laumon considers the `G_{∞'}`-module `F'_{η̄_{∞'}}` and the vanishing
  cycles `RΦ_{η̄_{∞'}}(pr^*(a_!K) ⊗ 𝓛(x·x')[1])` on `D ⊗_k ∞̄'`, for the projection
  `pr' : D × D'_{(∞')} → D'_{(∞')}` (SGA 7 XIII (2.1.1)). Here `𝓛(x·x')` is extended by
  zero from `A × A'` to `D × D'`.
- Proposition (2.3.3.1). (i) The restriction of these vanishing cycles to `U × ∞̄'` is
  zero. (ii) For every `i ≠ −1` the `G_{s×∞'}`-modules `R^iΦ(…)_{(s̄, ∞̄')}`, for
  `s ∈ S`, and the `G_{∞'}`-module `R^iΦ(…)_{(∞̄, ∞̄')}` are zero. (iii) There is an
  isomorphism of `G_{∞'}`-modules, functorial in the perverse sheaf `K`,

  ```
  F'_{η̄_{∞'}} ≅ ⊕_{s ∈ S} Ind_{G_{s×∞'}}^{G_{∞'}} R⁻¹Φ(…)_{(s̄, ∞̄')} ⊕ R⁻¹Φ(…)_{(∞̄, ∞̄')}.
  ```

  The group `G_{s×∞'}` acts on the stalk at the geometric point `(s̄, ∞̄')`. It is the
  open subgroup of `G_{∞'}` that fixes this geometric point, of index `deg(s)`.
- Proof. (i) follows from Laumon's (1.3.1.2). By SGA 7 XIII (2.1.7.1),
  `K'_{η̄_{∞'}} = RΓ(D ⊗_k ∞̄', RΨ_{η̄_{∞'}}(pr^*(a_!K) ⊗ 𝓛(x·x')[1]))`. Then (ii) and
  (iii) follow from (i) and from `RΨ = RΦ` here. These agree because the restriction of
  the kernel to `D × ∞'` is zero, by the definition of `𝓛(x·x')`.

## Conventions

- The coefficients are `Λ = Profinite.padicAlgClRingObj ℓ`, the condensed ring of
  `ℚ̄_ℓ`, for a finite field `k` and a prime `ℓ ≠ char k`. The inputs `K` are bounded
  constructible complexes on `A = (fourierLine k).left`. A complex is perverse when its
  Weil realization `weilRealization` satisfies `WeilComplex.IsCurvePerverse`. A lisse
  sheaf placed in degree `−1` is perverse, so `𝓗⁻¹` carries the generic stalk, as in
  Laumon.
- Laumon's kernel `pr^*(a_!K) ⊗ 𝓛(x·x')[1]` on `D × D'` is
  `infiniteFourierShiftedKernel ℓ ψ K = B̄_K[1]` of `FourierTraitRestriction`. The
  compactified transform is `M̄_K = compactifiedArithmeticFourier ℓ ψ K`, the complex
  `(Rq̄_* B̄_K)[1]` on `D'` for the proper projection
  `q̄ = infiniteFourierProjection k : D × D' → D'`.
- The trait at `∞'` is `S_∞ = Spec (endRing k)`, mapped to `D'` by
  `infiniteFourierTargetTrait k` with `1/x' = t`. `EndTraitHenselizationStatement` of
  `Traits` states that `endRing k` is the henselization of `k[t]` at `t`, so `S_∞` is
  Laumon's `D'_{(∞')}`, and `Gal(endGenericClosure k/endField k)` is `G_{∞'}`.
- The arithmetic chart at `∞'` is `(D × D') ×_{D'} S_∞ → S_∞`, the map
  `f_∞ = fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k)`.
  The kernel on it is `infiniteFourierChartKernel ℓ ψ K` of `KernelAcyclicity`. The
  strict trait is `S^nr = Spec (endStrictRing k)` with `endStrictRingHom k`. Its
  geometric special point `s̄` has residue field `strictResidueRing k`, an algebraic
  closure `k̄` of `k`. The special fibre of the strict chart is
  `fourierChartSpecial … = D × s̄`, Laumon's `D ⊗_k ∞̄'`. The vanishing cycles of the
  chart kernel on it are `infiniteFourierChartVanishingCycles ℓ ψ K`. Write `B` for the
  chart kernel, `B^nr` for its pullback `strictChartPullback` to the strict chart, and
  `RΦ(B)` for these vanishing cycles.
- Laumon's generic monodromy at `∞'` is the stalk `K'_{η̄_{∞'}}` with its action of
  `G_{∞'}`. The module realizes it as the nearby cycles of `M̄_K|_{S_∞}` on the identity
  chart `𝟙 : S_∞ → S_∞`: `infiniteFourierTargetNearbyCycles ℓ ψ K`, with the action
  `nearbyCyclesAction` of `NearbyCycles`, at the point `s̄` of the special fibre of that
  chart (`finiteFourierTargetPoint k` of `FourierFiniteCycles`). On the identity chart
  the special fibre is the point `s̄` and the geometric generic fibre is the geometric
  generic point `η̄` of `S_∞`. Since `η̄` is the spectrum of a separably closed field,
  the nearby cycles of a complex on the trait itself are its stalk at `η̄`
  (SGA 7 XIII (2.1.1)). `M̄_K` and `K'` have the
  same restriction to the geometric generic point at `∞'`, by
  `infiniteFourierGenericRestrictionIso` of `FourierTraitRestriction`. So for perverse
  `K` and `ψ ≠ 1` the degree `−1` cohomology of this stalk is `F'_{η̄_{∞'}}`.
- Laumon states (2.3.3.1) for perverse `K`. The module states (i), (iii) and their
  compatibilities for every bounded constructible `K`, and (ii) and the concentration of
  the generic monodromy in degree `−1` for perverse `K`.

## Transport of stalks

`pointStalkTransport Λ f C act x x' σ hσ τ hx` generalizes `pointStalkAction` of
`NearbyCycleContinuity` from one point to two. Let `C` be a complex on the special fibre
of a strict chart, with maps `act σ : L(s_σ)^* C ⟶ C` for the automorphisms `s_σ`
(`strictChartSpecialGalois`). Let `x, x'` be points of the special fibre with values in
a ring `F`, and `τ` an endomorphism of `F` with `x ≫ s_σ = Spec τ ≫ x'`. The transport
is the map of stalk coefficient complexes `pointStalkComplex` from `x'` to `x`, formed
as `pointStalkAction` is: it uses `act σ` pulled back along `x`, the composition
isomorphisms for `x ≫ s_σ = Spec τ ≫ x'`, and the adjunction of `Spec τ` over `Spec ℤ`.
`pointStalkTransport_self` proves that for `x' = x` it is `pointStalkAction`
(by `rfl`).

The Galois group acts on the special fibre `D × s̄` through its action on `k̄`. A point
`x` over `s̄` is moved to the point `x'` with `x ≫ s_σ = Spec τ_σ ≫ x'`, where
`τ_σ = strictResidueGalois σ`. The transports between the stalks at the points of one
orbit describe the induced representation of Laumon's (iii).

## Points and chart maps

- `infiniteFourierInfinity k` is the section `∞ × D'` of `q̄`, the point at infinity
  `ProjectiveLine.infinity` of the relative projective line over `D'`.
  `infiniteFourierInfinity_comp` proves that it is a section of `q̄`.
- `infiniteFourierInfinitySection k : S_∞ ⟶ (D × D') ×_{D'} S_∞` is its base change,
  and `infiniteFourierInfinityPoint k` is its value `(∞, ∞')` at the closed point
  `Spec k` of `S_∞`. `infiniteFourierInfinityPoint_comp` proves that it lies over the
  closed point.
- `infiniteFourierInfinityStrictPoint k` is the geometric point `(∞, s̄)` of `D × s̄`,
  `rationalStrictChartPoint` of `NearbyCycles` applied to `(∞, ∞')`. It is Laumon's
  `(∞̄, ∞̄')`.
- `infiniteFourierChartMap k`, `infiniteFourierChartSpecialMap k` and
  `infiniteFourierChartModelMap k` are the maps of strict charts, of special fibres and
  of nearby-cycles models induced by `f_∞`, from the chart at infinity to the identity
  chart of `S_∞`. They are `strictChartMap`, `strictChartSpecialMap` and
  `traitNearbyModelMap` of `IsolatedNearbyCycles`. The map
  `c = infiniteFourierChartMap k` is the base change of `q̄` to `S^nr` and is proper.
  Its special-fibre map `c_s : D × s̄ → s̄` is the structure map.
- `infiniteFourierInfinityStrictPoint_comp` proves that `(∞, s̄)` maps to `s̄` under
  `c_s`. `infiniteFourierTargetChart_comp` proves that on the identity chart the
  structure map `e : strictChart (𝟙) ⟶ S^nr`, followed by
  `fourierStrictTargetMap (infiniteFourierTargetTrait k) : S^nr ⟶ D'`, equals the chart
  projection followed by `infiniteFourierTargetTrait k`.
- `infiniteFourierSingularPoints k U`, for an open `U ⊆ A`, is the type of points
  `x : Spec k̄ ⟶ D × s̄` with `x ≫ c_s = s̄` whose image is not in the open `U × s̄`
  (`infiniteFourierLisseSpecialOpen k U` of `KernelAcyclicity`). These are the
  geometric points of `D × s̄` over `s̄` lying over the closed points of `D − U`. When
  `U` is the open of lissity of `K`, they lie over `S` and over `∞`. The geometric
  points over a closed point `s` of degree `d` form one orbit of the Galois group, of
  size `d`. The point `(∞, s̄)` lies over `s̄` by `infiniteFourierInfinityStrictPoint_comp`
  and outside `U × s̄` because `U ⊆ A`; the module does not prove the second fact.

## The comparison and the restrictions

- `infiniteFourierTargetComplex ℓ ψ K` is the pullback `M̄_K|_{S_∞}`, and
  `infiniteFourierTargetNearbyCycles ℓ ψ K` its nearby cycles on the identity chart.
  `infiniteFourierTargetComplexMap`, `infiniteFourierShiftedKernelMap` and
  `infiniteFourierChartKernelMap` are the maps of these complexes, of `B̄_K[1]` and of
  the chart kernel induced by a morphism `g : K ⟶ K₂` of inputs.
- `infiniteFourierTargetComparison ℓ ψ K` maps the strict pullback of `M̄_K|_{S_∞}` on
  the identity chart to `Rc_* B^nr`. It is, in order: the composition isomorphisms of
  `L(·)^*`, which use `infiniteFourierTargetChart_comp`; `Le^*` of the trait
  restriction `infiniteFourierTraitRestrictionMap ℓ ψ K : L(b^nr)^* M̄_K ⟶ Rπ_* Y` of
  `FourierTraitRestriction`, with `π = c ≫ e` the strict projection
  (`strictChartMap_structure`) and `Y` the pullback of `B̄_K[1]` to the strict chart;
  the composition isomorphism `R(c ≫ e)_* ≅ Re_* Rc_*`; the counit of `Le^* ⊣ Re_*`;
  and `Rc_*` of the composition isomorphism `Y ≅ B^nr`. The trait restriction map is the
  proper base change of `FourierTraitRestriction`, and the counit is invertible
  because `e` is an isomorphism.
- `infiniteFourierExchange ℓ ψ K : Ψ(M̄_K|_{S_∞}) ⟶ Rc_{s*} RΦ(B)` is the composite of
  three maps on the special fibre `s̄` of the identity chart. The first is the nearby
  cycles of `infiniteFourierTargetComparison`. The second is the proper exchange
  `Ψ(Rc_* B^nr) ⟶ Rc_{s*} Ψ(B^nr)` of SGA 7 XIII (2.1.7.1)
  (`NearbyCyclesModel.Hom.pushforwardExchange` for `infiniteFourierChartModelMap k`).
  The third is `Rc_{s*}` of the map `Ψ(B^nr) ⟶ RΦ(B)` of the vanishing-cycles triangle
  `chartVanishingTriangle` of `VanishingCycles`.
- `infiniteFourierStalkRestriction ℓ ψ K x hx`, for a point `x` of `D × s̄` with
  `hx : x ≫ c_s = s̄`, is the restriction

  ```
  Ls̄^* Ψ(M̄_K|_{S_∞}) ⟶ Ls̄^* Rc_{s*} RΦ(B) ≅ Lx^* Lc_s^* Rc_{s*} RΦ(B) ⟶ Lx^* RΦ(B).
  ```

  The arrows are `Ls̄^*` of `infiniteFourierExchange`, `leftDerivedUpperStarCompOfEq`
  for `hx`, and the counit of `Lc_s^* ⊣ Rc_{s*}` at `x`. The special fibre of the
  identity chart is the point `s̄`, so the stalk at `s̄` of `Rc_{s*} RΦ(B)` is
  `RΓ(D × s̄, RΦ(B))`. The last arrow restricts these global sections to the stalk at
  `x`.
- `pointComplexMap` of `FourierFiniteCycles` applies the construction of
  `pointStalkComplex` to a map of complexes on a point. On these complexes
  `rationalPointStalkAction` of `NearbyCycleContinuity` is the action of `G_{∞'}` at the
  lift `s̄` of the closed point of `S_∞`.

## The conditions

`IsInfiniteFourierStationaryPhase ℓ ψ S K` takes vanishing-cycles maps `S` on the chart
at infinity (`VanishingCyclesMaps` of `VanishingCycles`). It is the conjunction of four
clauses.

1. The map `Ψ(B^nr) ⟶ RΦ(B)` of the vanishing-cycles triangle is an isomorphism. This
   is Laumon's `RΨ = RΦ`.
2. For every open `U ⊆ A` on which all cohomology sheaves of `K` are lisse
   (`IsAdicLisseSheaf` of the restrictions of `curveCohomologySheaf`):
   - `RΦ(B)` restricted to `U × s̄` is zero. This is Laumon's (2.3.3.1)(i). It is also
     the conclusion of `InfiniteFourierChartAcyclicityStatement` of
     `KernelAcyclicity`. It is repeated here because the row asks for the support of
     `RΦ` together with the decomposition.
   - The fan with vertex `Ls̄^* Ψ(M̄_K|_{S_∞})` and the projections
     `infiniteFourierStalkRestriction ℓ ψ K x` to the stalks `Lx^* RΦ(B)`, indexed by
     `x : infiniteFourierSingularPoints k U`, is a limit fan. So the generic monodromy
     is the product of the stalks of `RΦ(B)` at the geometric points over `s̄` outside
     `U × s̄`. This is Laumon's (iii) as an isomorphism of complexes.
3. For every `σ ∈ G_{∞'}` and points `x, x'` over `s̄` with
   `x ≫ s_σ = Spec τ_σ ≫ x'`, `pointComplexMap` of the restriction at `x'` followed by
   `pointStalkTransport` from `x'` to `x` for the action `S.act` on `RΦ(B)` equals the
   action `rationalPointStalkAction` of `σ` on the generic monodromy, induced by
   `nearbyCyclesAction`, followed by `pointComplexMap` of the restriction at `x`.
4. The restrictions are natural in `K`. For `g : K ⟶ K₂` and every point `x` over `s̄`,
   the restriction at `K` followed by `Lx^*` of `S.map` of the pulled-back
   `infiniteFourierChartKernelMap g` equals `Ls̄^*` of the nearby cycles of the
   pulled-back `infiniteFourierTargetComplexMap g` followed by the restriction at `K₂`.

Clauses 2 and 3 together are Laumon's decomposition into induced representations. Let
`s` be a closed point of `D − U` of degree `d`, and `x₀` a geometric point over it. The
`d` geometric points over `s` form the orbit of `x₀`, and the subgroup of `G_{∞'}`
fixing `x₀` is `G_{s×∞'}`, of index `d`. By clause 3 the restrictions at the points of
the orbit identify the corresponding factor of the product, with the transported action,
with `Ind_{G_{s×∞'}}^{G_{∞'}}` of the stalk at `x₀`. The point `(∞, s̄)` is fixed by
`G_{∞'}`; there clause 3 is the compatibility of the restriction with
`rationalPointStalkAction` (`pointStalkTransport_self`).

`S` is existential in the statement. The vanishing cycles of `VanishingCycles` are
chosen cones, so the maps on them are not determined by the triangles in general.
`VanishingCyclesMaps.IsSystem` states that `S` is functorial and equivariant and
compatible with changes of coefficients and of generic fibre. On the target side the
module uses the nearby cycles of the identity chart and their action
`nearbyCyclesAction` directly, so no choice is needed there.

## The statement

`FourierInfinityStationaryPhaseStatement` quantifies over a finite field `k`, a prime
`ℓ` with `ringChar k ≠ ℓ`, and a character `ψ : k → ℚ̄_ℓ^×` with `ψ ≠ 1`. It asserts
two things.

- For every `K` whose Weil realization is perverse, the cohomology modules
  `pointStalkCohomology` of the generic monodromy at `s̄` vanish in all degrees
  `n ≠ −1`, and so do those of the stalk of `RΦ(B)` at every point `x` of `D × s̄` over
  `s̄`. The second is Laumon's (2.3.3.1)(ii), extended to the points where `RΦ(B)` is
  zero. The first is the concentration of `K'_{η̄_{∞'}}` in degree `−1`.
- There are vanishing-cycles maps `S` on the chart at infinity with `S.IsSystem` such
  that `IsInfiniteFourierStationaryPhase ℓ ψ S K` holds for every bounded constructible
  `K`.

The statement is true as stated.

- Clause 1 holds because the restriction of `B^nr` to the special fibre is zero, the
  first part of the second conjunct of `InfiniteFourierChartAcyclicityStatement`.
  The kernel is extended by zero across `D × ∞'`. In the vanishing-cycles triangle
  `Li^* B^nr ⟶ Ψ(B^nr) ⟶ RΦ(B)`, the first term is then zero.
- In clause 2, the vanishing on `U × s̄` holds for `ψ ≠ 1` and every bounded
  constructible `K` lisse on `U`, by Laumon's (1.3.1.2). It is the second part of the
  second conjunct of `InfiniteFourierChartAcyclicityStatement`. The trait restriction map is an
  isomorphism by proper base change, the proper exchange is an isomorphism for the
  proper map `c` (SGA 7 XIII (2.1.7.1)), and so is the map of clause 1. So
  `infiniteFourierExchange` is an isomorphism, and the generic monodromy is
  `RΓ(D × s̄, RΦ(B))`. Every bounded constructible `K` is lisse on a dense open `U_K` of
  `A`, so `RΦ(B)` is supported on the finite set of geometric points over `D − U_K`.
  Its global sections are then the direct sum of its stalks at these points, and the
  restrictions are the projections. For a given `U`, the index set
  `infiniteFourierSingularPoints k U` contains these points, and the stalks at the
  other indices are zero. A fan whose extra factors are zero objects is a limit fan
  exactly when its restriction to the other factors is. This also covers `U = ∅`.
- For `ψ ≠ 1` and perverse `K` the transform `K'` is perverse (Laumon (1.3.2.3)), so its
  generic stalk is concentrated in degree `−1`. By clause 2, applied to the open of
  lissity of `K`, the stalk of `RΦ(B)` at a point over `s̄` is either zero or a direct
  factor of the generic monodromy. So it is concentrated in degree `−1` too.
- Clauses 3 and 4 and the system `S` come from the canonical vanishing cycles functor
  of SGA 7 XIII, with its action of `G_{∞'}` and its proper exchange. The canonical
  constructions are natural in `K`. The trait restriction, the proper exchange and the
  restriction to the points of `D × s̄` commute with the Galois action, which moves the
  stalk at `x'` to the stalk at `x`. Every chosen cone is isomorphic to the canonical
  vanishing cycles by an isomorphism of triangles whose first two components are
  identities. Transporting the canonical maps along these isomorphisms gives `S`. Since
  the first term of the triangle of `B^nr` is zero, the action `S.act` at the chart
  kernel and the maps `S.map` of clause 4 are determined by the triangles, by
  `VanishingCyclesMaps.IsSystem`.
- The hypothesis `ψ ≠ 1` is needed. For `ψ = 1` the kernel is `pr^*(a_!K)[1]` extended
  by zero across `D × ∞'`. Its nearby cycles are those of `pr^*(a_!K)[1]` on all of
  `D × S_∞`, which is pulled back from `D` over the field `k` and hence locally acyclic
  relative to the trait (SGA 4½ *Th. finitude* Cor. 2.16). So `RΦ(B) = RΨ(B)` is the
  pullback of `(a_!K)[1]` to `D × s̄`. For `K = Λ[1]` it is not zero on `A × s̄`, and the
  first part of clause 2 fails for `U = A`.

## Correspondence with the row

| Row item | Declaration |
| --- | --- |
| use the trait restriction at `∞'` to identify the generic monodromy with the nearby cycles of the strict target pushforward | `infiniteFourierTargetComparison`, built from `infiniteFourierTraitRestrictionMap`; `infiniteFourierTargetNearbyCycles` |
| proper exchange over that trait | `infiniteFourierExchange`, through `NearbyCyclesModel.Hom.pushforwardExchange` |
| zero special restriction of the kernel, nearby and vanishing cycles agree | clause 1 of `IsInfiniteFourierStationaryPhase` |
| infinite-chart acyclicity leaves the finite singular locus of `K` and source infinity | clause 2, first part; the index type `infiniteFourierSingularPoints` |
| the finite-support decomposition, induced from the finite residue degrees, plus the contribution at infinity | clause 2, second part (limit fan of `infiniteFourierStalkRestriction`), with the permutation action of clause 3 (`pointStalkTransport`) |
| other cohomological degrees vanish | the first part of `FourierInfinityStationaryPhaseStatement` |
| preserve the decomposition under morphisms and the residue action | clauses 4 and 3 |

The row's statement `FourierInfinityStationaryPhaseStatement` is split into the
statement itself and the predicate `IsInfiniteFourierStationaryPhase`, which holds the
conditions at one input. The remaining definitions are the points, chart maps,
comparison maps, restrictions and transports that the statement needs and that the
Library does not otherwise contain.

## External declarations

The module uses the following declarations of the Library.

- `Traits`: `endRing`, `endField`, `endGenericClosure`, `endResidue`, `endStrictRing`,
  `endStrictRingHom`, `endStrictTrait`, `endUnramifiedField` and
  `laurentSeriesRatFuncAlgebra`. `StrictTargetTrait`: `strictResidueRing`,
  `strictResidueBaseHom`, `strictMaximalIdeal`, `strictRingGalois`,
  `strictRingGalois_comp_endStrictRingHom` and `strictResidueGalois`.
- `NearbyCycles`: `strictChart`, `strictChartStructure`, `strictChartProjection`,
  `strictChartPullback`, `strictChartSpecial`, `strictChartSpecialGalois`,
  `strictTraitSpecialPoint`, `traitNearbyModel`, `chartNearbyCycles`,
  `nearbyCyclesAction` and `rationalStrictChartPoint`. `IsolatedNearbyCycles`:
  `strictChartMap`, `strictChartMap_structure`, `strictChartSpecialMap` and
  `traitNearbyModelMap`.
- `VanishingCycles`: `chartVanishingTriangle`, `chartVanishingCycles`,
  `VanishingCyclesMaps` with `VanishingCyclesMaps.map`, `VanishingCyclesMaps.act` and
  `VanishingCyclesMaps.IsSystem`. `NearbyCycleContinuity`: `pointStalkComplex`,
  `pointStalkCohomology`, `pointStalkAction` and `rationalPointStalkAction`.
- `FourierRealization`: `fourierLine`, `fourierDualCompletion`, `extendedFourierKernel`,
  `weilRealization` and the instances `instIsSeparatedHomSchemeFourierLine`,
  `instLocallyOfFiniteTypeHomSchemeFourierLine` and
  `instQuasiCompactHomSchemeFourierLine`. `FourierTraitRestriction`:
  `infiniteFourierProjection`, `infiniteFourierTargetTrait`,
  `infiniteFourierShiftedKernel`, `compactifiedArithmeticFourier`,
  `fourierTraitProjection`, `fourierStrictSourceMap`, `fourierStrictTargetMap`,
  `fourierStrictProjection` and `infiniteFourierTraitRestrictionMap`.
  `KernelAcyclicity`: `fourierChartSpecial`, `infiniteFourierChartKernel`,
  `infiniteFourierChartVanishingCycles` and `infiniteFourierLisseSpecialOpen`.
  `FourierFiniteCycles`: `finiteFourierTargetPoint` and `pointComplexMap`.
- `EulerPoincare`: `curveCohomologySheaf`.

Elaboration also uses auxiliary proofs that Lean generated in these Library modules,
some for declarations not listed above (`strictUniformizer`, `strictTraitGenericPoint`,
`strictChartGenericMap`, `finiteFourierShiftedKernel`, `finiteFourierChartKernel` and
`finiteFourierInfinitySection`), and the equation lemma `fourierStrictTargetMap.eq_1`,
which Lean records in `FourierFiniteCycles`.

The following weil-conjectures declarations are used directly in this module. Each
reports exactly `propext`, `Classical.choice` and `Quot.sound` under `#print axioms`,
except `CategoryTheory.MonObj.Γ`, which depends on no axioms. The statement and every
definition and theorem written in the module report exactly these three axioms. Of the
auxiliary declarations that Lean generates for the module, one proof reports only
`propext` and the notation auxiliaries report none; none depends on any other axiom.

- Geometry: `AlgebraicGeometry.ProjectiveLine.infinity` and
  `AlgebraicGeometry.ProjectiveLine.infinity_over` give the point at infinity of the
  relative projective line. `AlgebraicGeometry.Scheme.overProjectiveLine` is the
  projective line `D × D'` over `D'`.
- Perversity and lissity: `AlgebraicGeometry.WeilComplex`,
  `AlgebraicGeometry.instCategoryWeilComplex`,
  `AlgebraicGeometry.WeilComplex.IsCurvePerverse`,
  `AlgebraicGeometry.ProEtale.IsAdicLisseSheaf`, `AlgebraicGeometry.ProEtale.AdicSheaf`,
  `AlgebraicGeometry.ProEtale.adicUpperStar` (the notation `(f)^*ᵃ[ℓ]`),
  `AlgebraicGeometry.ProEtale.adicConstantSheaf`,
  `AlgebraicGeometry.ProEtale.adicConstantSheaf.monObj` and
  `AlgebraicGeometry.WeilCoefficients`.
- Nearby cycles: `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.Hom`,
  `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.Hom.pushforwardExchange`
  (the proper exchange) and
  `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles`.
- Derived functors and adjunctions:
  `AlgebraicGeometry.ProEtale.CondensedRing.upperStar` (the notation `(f)^*⟦Λ⟧`),
  `AlgebraicGeometry.ProEtale.CondensedRing.upperStar_additive`,
  `AlgebraicGeometry.ProEtale.CondensedRing.preservesKFlatQuasiIso_upperStar`,
  `AlgebraicGeometry.ProEtale.CondensedRing.lowerStar` (the notation `(f)_*⟦Λ⟧`),
  `AlgebraicGeometry.ProEtale.CondensedRing.lowerStar_additive`,
  `AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction`,
  `AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarComp`,
  `AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq`,
  `AlgebraicGeometry.ProEtale.CondensedRing.rightDerivedLowerStarComp`,
  `CategoryTheory.Functor.leftDerivedFunctor` (the notation `L(F)`),
  `CategoryTheory.Functor.rightDerivedFunctor` (the notation `R(F)`),
  `CategoryTheory.Functor.PreservesKFlatQuasiIso`,
  `CategoryTheory.Abelian.HasFunctorialFlatResolution`,
  `CategoryTheory.Abelian.HasKInjectiveResolutions`,
  `CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian` and
  `HasDerivedCategory.ofIsGrothendieckAbelian`.
- Stalk coefficient complexes, used by `pointStalkTransport` and `pointComplexMap`:
  `AlgebraicGeometry.ProEtale.specZ`, `AlgebraicGeometry.ProEtale.toSpecZ`,
  `AlgebraicGeometry.ProEtale.comp_toSpecZ`,
  `AlgebraicGeometry.ProEtale.CondensedRing.condensedRingCoefficientSections`,
  `AlgebraicGeometry.ProEtale.CondensedRing.condensedRingScalarSections`,
  `CategoryTheory.Mod.regularEndRingHom`, `ModuleCat.isGrothendieckAbelian_of_commRing`
  and `CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall`. The ring
  `CategoryTheory.MonObj.Γ`, the global sections `Γ(Λ)` of the coefficient ring object,
  with its instances `CategoryTheory.MonObj.Γ.instRing` and
  `CategoryTheory.MonObj.Γ.instCommRing`, enters through the types of the stalk
  coefficient complexes in `pointStalkTransport`.
- Adic coefficients: `Profinite.padicAlgClRingObj`,
  `Profinite.padicAlgClCondensedRing`, `Profinite.isCommMonObj_padicAlgClRingObj`,
  `AlgebraicGeometry.ProEtale.condensedRingObj`,
  `AlgebraicGeometry.ProEtale.isCommMonObj_condensedRingObj`,
  `AlgebraicGeometry.ProEtale.BoundedConstructible` and
  `AlgebraicGeometry.ProEtale.boundedConstructible`.
- Instances found by elaboration for the monoidal, abelian and sheaf structures of
  the coefficient categories:
  `AddCommGrpCat.hasFunctorialFlatResolution`, `AddCommGrpCat.monoidalCategory`,
  `AddCommGrpCat.monoidalClosed`, `AddCommGrpCat.monoidalPreadditive`,
  `AddCommGrpCat.symmetricCategory`,
  `CategoryTheory.BraidedCategory.preservesColimitsOfShape_flip_curriedTensor_obj`,
  `CategoryTheory.Mod.braidedCategory`, `CategoryTheory.Mod.hasExactColimitsOfShape_int`,
  `CategoryTheory.Mod.hasFunctorialFlatResolution`, `CategoryTheory.Mod.instAbelian`,
  `CategoryTheory.Mod.instPreadditive`, `CategoryTheory.Mod.monoidalCategory`,
  `CategoryTheory.Mod.monoidalClosed`,
  `CategoryTheory.Mod.instMonoidalPreadditive_weilConjectures`,
  `CategoryTheory.Mod.instIsGrothendieckAbelian_weilConjectures`,
  `CategoryTheory.Mod.instHasColimitsOfShapeOfPreservesColimitsOfShapeTensorLeft_weilConjectures`,
  `CategoryTheory.Sheaf.monObj_sheafCompose_obj`,
  `CategoryTheory.Sheaf.monoidalPreadditive`,
  `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall`,
  `CategoryTheory.GrothendieckTopology.braidedCategory_sheaf_of_essentiallySmall`,
  `CategoryTheory.GrothendieckTopology.hasSheafify_proEtTopology`,
  `CategoryTheory.GrothendieckTopology.isGrothendieckAbelian_sheaf_proEtTopology`,
  `CategoryTheory.InternalAbelianSheafModule.comparison_essentiallySmall`,
  `AlgebraicGeometry.ProEtale.hasFunctorialFlatResolution_sheaf`,
  `AlgebraicGeometry.ProEtale.sheafMonoidalCategory`,
  `AlgebraicGeometry.ProEtale.sheafBraidedCategory`,
  `AlgebraicGeometry.ProEtale.sheafSymmetricCategory`,
  `AlgebraicGeometry.ProEtale.sheafMonoidalClosed`,
  `AlgebraicGeometry.ProEtale.preservesColimitsOfSize_tensorLeft_sheaf`,
  `AlgebraicGeometry.ProEtale.preservesColimitsOfSize_tensorRight_sheaf`,
  `AlgebraicGeometry.ProEtale.preservesFiniteColimits_tensorLeft_sheaf`,
  `AlgebraicGeometry.ProEtale.upperStarFromPoint`,
  `AlgebraicGeometry.ProEtale.laxBraided_upperStarFromPoint`,
  `AlgebraicGeometry.ProEtale.CondensedRing.supportModules`,
  `AlgebraicGeometry.ProEtale.CondensedRing.supportModules_grothendieck`,
  `AlgebraicGeometry.ProEtale.ModuleObjectRingedComparison.coefficientMonoid`,
  `AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory`,
  `AlgebraicGeometry.ProEtale.QuotientChange.Modules`,
  `SheafOfModules.RingedCoefficientProjection.cachedSheafifyModules` and
  `SheafOfModules.RingedCoefficientProjection.cachedWeakSheafifyModules`.
- Local instances `finiteProperCache9` and `finiteProperCache11` of the module
  `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteProperBaseChange`,
  declared there with `local instance` and recorded under these names. They are the
  monoidal structures given by Mathlib's `CategoryTheory.Sheaf.monoidalCategory` on
  abelian sheaves on the pro-étale site of a scheme and on condensed abelian groups.
  Elaboration uses them in auxiliary proofs of `pointStalkTransport`,
  `infiniteFourierTargetComplex`, `infiniteFourierChartKernelMap`,
  `infiniteFourierTargetComparison`, `infiniteFourierStalkRestriction` and
  `IsInfiniteFourierStationaryPhase`.
- Private instances found by elaboration, grouped by defining module. Lean
  records each one under the name `_private.<module>.0.<name>`.
  - `WeilConjectures.AlgebraicGeometry.FiniteTypeAlgClHeartFiniteImage`:
    `AlgebraicGeometry.ProEtale.CondensedRing.cachedExactSequential`,
    `AlgebraicGeometry.ProEtale.CondensedRing.cachedModulePreadditive`,
    `AlgebraicGeometry.ProEtale.CondensedRing.cachedTensorLeftSequential` and
    `AlgebraicGeometry.ProEtale.CondensedRing.cachedTensorRightSequential`.
  - `WeilConjectures.AlgebraicGeometry.ProperBaseChange.CechPerfectModelCompleteness`:
    `AlgebraicGeometry.Scheme.proEtaleSiteSmall`.
  - `WeilConjectures.AlgebraicGeometry.QuotientChange.ScalarPullbackSquareCoherence`:
    `AlgebraicGeometry.ProEtale.QuotientChange.module_tensor_four`,
    `AlgebraicGeometry.ProEtale.QuotientChange.module_tensor_left` and
    `AlgebraicGeometry.ProEtale.QuotientChange.module_tensor_right`.
  - `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteCoefficientProperFormulaTools`:
    `AlgebraicGeometry.ProEtale.CondensedRing.modulesFlat`.
  - `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteModelStratumFiltration`:
    `essentiallySmallSelfInstance`.
  - `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperLowerStar`:
    `AlgebraicGeometry.ProEtale.CondensedRing.cachedCoequalizers`.
- Auxiliary proofs that Lean generated in weil-conjectures modules, listed by
  parent declaration and suffix:
  `AlgebraicGeometry.ProEtale.AdicSheaf._proof_1`,
  `AlgebraicGeometry.ProEtale.boundedConstructible._proof_1`,
  `AlgebraicGeometry.ProEtale.boundedConstructible._proof_2`,
  `AlgebraicGeometry.ProEtale.boundedConstructible._proof_3`,
  `AlgebraicGeometry.ProEtale.boundedConstructible._proof_5`,
  `AlgebraicGeometry.ProEtale.CondensedRing.condensedRingScalarSections._proof_2`,
  `AlgebraicGeometry.ProEtale.CondensedRing.condensedRingScalarSections._proof_3`,
  `AlgebraicGeometry.ProEtale.CondensedRing.condensedRingScalarSections._proof_6`,
  `AlgebraicGeometry.ProEtale.CondensedRing.condensedRingScalarSections._proof_9`,
  `AlgebraicGeometry.ProEtale.CondensedRing.supportModules._proof_1`,
  `AlgebraicGeometry.ProEtale.CondensedRing.supportModules._proof_2`,
  `AlgebraicGeometry.ProEtale.QuotientChange.Modules._proof_1`,
  `AlgebraicGeometry.ProEtale.QuotientChange.Modules._proof_2`,
  `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall._proof_1`,
  `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall._proof_2`,
  `Profinite.padicIntegersRingObj._proof_1`,
  `Profinite.padicIntegersRingObj._proof_2` and
  `AlgebraicGeometry.ProEtale.pointLowerStar._proof_1`.
  The parents `Profinite.padicIntegersRingObj` and
  `AlgebraicGeometry.ProEtale.pointLowerStar` are not themselves used directly.

As in `NearbyCycles`, the module switches off the weil-conjectures instances
`CategoryTheory.sfbRegularAbMonoidal` and `CategoryTheory.sfbRegularAbSymmetric`.
For that monoidal structure on abelian sheaves `Profinite.padicAlgClRingObj ℓ` is not
a ring object. As in `FourierRealization`, it also switches off
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`, whose morphisms lie in
another universe. No term of the module uses these three instances. As in
`NearbyCycles`, the derived categories are those of the local instance
`HasDerivedCategory.ofIsGrothendieckAbelian`, installed with priority 20000 by the
`attribute [local instance 20000]` line.
