# The torsor trace field of the cohomology comparison

`CohomologyComparison P D` (module `Langlands.Geometry.LambdaAdicCoherentComparisonInputs`)
asks, for realization data `D`, for isomorphisms between the λ-adic étale cohomology
`etaleCohomology P X i` of lisse systems on a proper `Ω`-scheme `X` and the compactly supported
pro-étale cohomology `proEtaleCohomology ℓ X i` of their realizations, compatible with proper
pullback (`cohomologyPullback`), with proper endomorphisms (`cohomologyEndomorphism`) and with
the trace along finite geometric torsors (`cohomologyTrace`). This module shows that the last
two fields follow from the first two, given the pro-étale identity
`ProEtaleTorsorTracePullback` of the module `Langlands.Geometry.ProEtaleTorsorTracePullback`.
For λ-adic cohomology in the sense of Deligne, *Rapport sur la formule des traces*, SGA 4½,
2.9–2.11, this is the familiar argument that a cohomology theory compatible with pullbacks is
compatible with the trace of a Galois covering, because pullback along the covering is injective
after inverting the order of the group.

## Statements

- `CohomologyPullbackComparison P D` is a structure with the fields `cohomologyIso` and
  `cohomologyPullback` of `CohomologyComparison`. Compatibility with proper pullback
  (`CohomologyPullbackCompatible`) is asked only for the standard derived categories
  `HasDerivedCategory.standard` of étale module sheaves and of `𝒪`-modules.
- `CanonicalCohomologyPullbackComparison P Ω`: every `D : RealizationData P` with
  `D.HasCanonicalPullback` admits a `CohomologyPullbackComparison P D`.
- `CanonicalCohomologyPullbackComparisonStatement` is this in the setting of
  `CoherentComparisonStatement`, with the same binders as `CanonicalCohomologyComparisonStatement`:
  a finite field `k` with algebraic closure `Ω`, a complete discrete valuation ring `𝒪` of
  characteristic zero with finite residue field of characteristic `ℓ ≠ char k`, its fraction
  field `K` and a coefficient presentation `P`.
- `CohomologyComparisonTraceReductionStatement` is the implication
  `CanonicalCohomologyPullbackComparisonStatement.{u} → ProEtaleTorsorTracePullbackStatement.{u} →
  CanonicalCohomologyComparisonStatement.{u, wX, wY, wR}`. The theorem
  `cohomologyComparisonTraceReduction` proves it.

## Auxiliary results

- Additivity instances for `lambdaModules K` (via `limMap_add_of_nat` and
  `LinearMap.baseChange_add`), `ModuleCat.extendScalars`, `ModuleCat.uliftFunctor`,
  `extendedLambdaModules P` and `pointGrade ℓ Ω i`.
- `RealizationData.pullbackIso_hom_app_congr` compares the pullback isomorphisms of `D` along
  equal morphisms. `RealizationData.pullbackIso_comp_congr` says: for `f ≫ g = k`, the inverse
  of the pullback isomorphism of `g`, pulled back along `f`, followed by the inverse of the
  composition isomorphism `boundedConstructibleUpperStarComp` and by the pullback isomorphism of
  `k`, is the pullback isomorphism of `f` followed by the coefficient identification
  `f^* g^* S ≅ k^* S`. The proof
  uses the axiom `D.pullbackComp`.
- `proEtalePullback_naturality`: the proper pullback `proEtalePullback ℓ f` is natural in the
  coefficient complex. It is `compactPullback_naturality` of the `weil-conjectures` package,
  rewritten with `compactPullback_app`.
- `RealizationData.deckCoefficient X Q γ S` is the coefficient map `σ_γ^* π^* S → π^* S` of the
  deck transformation `σ_γ = torsorDeck X Q γ` of the torsor `π = torsorProjection X Q`. It is
  built from `inverseImageComp` and `inverseImageCongr` along `σ_γ ≫ π = π`.
- `RealizationData.torsorDeck_proEtalePullback` rewrites the deck summand of
  `ProEtaleTorsorTracePullback`, conjugated by the pullback isomorphism of `D` along `π`, as the
  proper pullback along `σ_γ` followed by `D.pullbackCoefficient σ_γ (deckCoefficient X Q γ S)`.
  The proof uses `proEtalePullback_naturality` and `RealizationData.pullbackIso_comp_congr`.
- `cohomologyPullbackCompatible_of_standard`: if `CohomologyPullbackCompatible` holds for the
  standard derived categories, it holds for any choice. The étale cohomology pullback does not
  depend on that choice (`cohomologyPullback_eq_of_hasDerivedCategory`), and the derived
  categories enter `CohomologyPullbackCompatible` only through it.

## The trace field

`CohomologyPullbackComparison.cohomologyTrace_eq` proves the `cohomologyTrace` square from
`cohomologyPullback` and `ProEtaleTorsorTracePullback`. Fix a proper `X`, a finite geometric
torsor `Q` under a finite group `Γ` with total scheme `Y` and projection `π`, a degree `i` and a
lisse system `S` on `X`. Put `T = π^* S` (via `D.pull`) and `M = D.realize X S`. Write

- `e_X`, `e_Y` for the components of `cohomologyIso` at `S` and `T`;
- `p` for the étale pullback along `π` on `etaleCohomology` and `t` for the étale trace
  (`inverseImageTrace`);
- `p'` for the pro-étale pullback `proEtalePullback ℓ π M` followed by
  `D.pullbackCoefficient π (𝟙 T)`, and `t'` for the inverse of the pullback isomorphism of `D`
  followed by the Galois covering trace `proEtaleTrace ℓ X Q hQ M`, both after
  `pointGrade ℓ Ω i`. Here `hQ` is the finite geometric torsor hypothesis.

The proof uses the standard derived categories.

1. `cohomologyPullback` along `π` with `a = 𝟙 T` gives `p ≫ e_Y = e_X ≫ p'`.
2. `cohomologyPullback_inverseImageTrace` gives `p ≫ t = |Γ| • 𝟙`. The order `|Γ|` is invertible
   in `ℚ̄_ℓ`, and `p' = e_X⁻¹ ≫ p ≫ e_Y`, so `p'` has the left inverse
   `|Γ|⁻¹ • (e_Y⁻¹ ≫ t ≫ e_X)` and is a monomorphism.
3. It is therefore enough to show `(t ≫ e_X) ≫ p' = (e_Y ≫ t') ≫ p'`. The left side is
   `t ≫ p ≫ e_Y`. By `inverseImageTrace_cohomologyPullback`, `t ≫ p` is the sum over `γ` of the
   étale pullbacks along `σ_γ` followed by the coefficient maps `deckCoefficient`. By
   `cohomologyPullback` along `σ_γ` with `a = deckCoefficient X Q γ S`, each summand followed by
   `e_Y` is `e_Y` followed by the pro-étale pullback along `σ_γ` and
   `D.pullbackCoefficient σ_γ (deckCoefficient X Q γ S)`.
4. On the right side, `ProEtaleTorsorTracePullback` rewrites `t' ≫ p'` as the sum of the deck
   summands. `RealizationData.torsorDeck_proEtalePullback` identifies them term by term with
   those of step 3.

## The reduction

`CohomologyPullbackComparison.toCohomologyComparison` builds a `CohomologyComparison P D` at any
universes `wX`, `wY`, `wR` from a `CohomologyPullbackComparison P D` and
`ProEtaleTorsorTracePullback ℓ Ω`:

- `cohomologyIso` is kept;
- `cohomologyPullback` comes from `cohomologyPullbackCompatible_of_standard`;
- `cohomologyEndomorphism` is the case `Y = X` of the same;
- `cohomologyTrace` is `cohomologyTrace_eq`.

`cohomologyComparisonTraceReduction` applies this to the comparison supplied by the first
premise for each `D` with canonical pullbacks, and to the second premise at `ℓ` and `Ω`.
