# Fréchet continuation of the Kazhdan–Patterson Eisenstein series of compact-finite sections

The module `Langlands.Covering.KazhdanPatterson.KPCoverFrechetContinuationKFinite` states, in
the namespace `Langlands.KazhdanPatterson`, the restriction of
`KPCoverFrechetContinuationStatement` (module
`Langlands.Covering.KazhdanPatterson.KPEisensteinLocalRegularizationInputs`) to the sections that
are finite under the archimedean compact subgroup, and proves it from the `K_∞`-finite
Fréchet continuation of Eisenstein series on finite central coverings,
`Langlands.Covering.CentralCover.CoverEisensteinMeromorphicContinuationStatement` (module
`Langlands.Covering.CentralCoverEisensteinStatements`). The module does not prove the
hypothesis.

## Declarations

- `KPCoverFrechetContinuationKFiniteStatement`: the data and hypotheses are those of
  `KPCoverFrechetContinuationStatement` (arbitrary cocycle data `D`, the rational lift `σ`, the
  characters `ε`, `ω` with exponent `l`, a continuation `Eis` with domain of holomorphy `U`
  that equals the Eisenstein series of the flat family when `l + Re ν` is dominant). The
  conclusion, the Fréchet form `IsKPFrechetMeromorphic … (fun ν => Eis ν f) (fun _ => True)`
  for every closed matrix embedding `rho` and every smooth atlas of `GL_r`, is asserted for the
  sections `f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω` that satisfy in addition
  `IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f`: the right
  translates of `f` by the preimage in the cover of the archimedean standard compact subgroup
  span a finite-dimensional space. This is the only change from
  `KPCoverFrechetContinuationStatement`.
- `kpCoverFrechetContinuationKFinite_of_frechetContinuation`: the statement for all smooth
  sections of finite level implies the restricted one, by forgetting the extra hypothesis.
- `KPCoverFrechetContinuationKFiniteReductionStatement`: the implication
  `CoverEisensteinMeromorphicContinuationStatement.{u, max u w} →
  KPCoverFrechetContinuationKFiniteStatement.{u, w}`, with the hypothesis at the universe
  `max u w` of the Kazhdan–Patterson cover. It is derived content: an implication between two
  Library statements, whose mathematical source is the specialization of Bernstein–Lapid,
  *On the meromorphic continuation of Eisenstein series*, Theorem 2.3 (1) in the Fréchet form of
  the Corollary of §8.6, to the standard Borel subgroup of `GL_r` on the Kazhdan–Patterson
  cover. `kpCoverFrechetContinuationKFiniteReduction` proves it.
- `kpCoverFrechetContinuationKFinite_of_coverEisensteinTheorem`: the same conclusion from
  `CoverEisensteinTheoremStatement.{u, max u w}`, through its first conjunct, which is
  `CoverEisensteinMeromorphicContinuationStatement`.

## Proof of the reduction

Fix the data of the restricted statement, a section `f ∈ 𝓕₀(ω)` finite under the archimedean
compact subgroup, the matrix embedding `rho` and the atlas data `hsmooth`, `hcalc`.

1. **The section is an automorphic function on the cover.** By
   `mem_kpArchimedeanFiniteEisensteinSections`, `f` lies in the space of compact-finite sections,
   and `isCoverAutomorphicFunctionOn_kpArchimedeanFiniteEisensteinSections` gives
   `IsCoverAutomorphicFunctionOn` for `kpCoverProjection D` and the subgroup
   `kpStandardBorelCoverSubgroup D σ`, with the compact subgroup rewritten as the preimage of
   the archimedean part of `standardCompactPoints K r` by
   `kpArchimedeanCompact_eq_comap_ofInfinite`.
2. **Specialization.** Apply the hypothesis to `G = kpLinearScheme K r`, the standard Borel
   subgroup of `family K r` at `kpBorelIndex K r` with its root presentation, split component
   and maximal split diagonal torus, the cover `D.cocycle.Extension` with the adelic topology of
   `D` and the projection `kpCoverProjection D` (a finite central covering by
   `isFiniteCentralCovering_kpCoverProjection`), the rational lift `kpCoverRationalLift D σ`,
   the unipotent lift `kpStandardBorelUnipotentLift`, the maximal compact subgroup
   `standardCompactPoints K r` with its Iwasawa decomposition, and the function `f`. This gives
   a continuation `E'` that equals the scheme Eisenstein series for sufficiently regular
   parameters, and, in every linear chart near every point, a meromorphic function with values
   in one space `UniformGrowthFrechetSpace` of fixed exponent and finite level, whose underlying
   functions are the values of `E'` on its domain of holomorphy.
3. **Diagonal coordinates.** Put `E₁ ν = E' (e ν)` for `e = kpBorelParameterEquiv K r`. The
   charts in the coordinate system `e` give `IsKPFrechetMeromorphic … E₁ (fun _ => True)`.
4. **One domain for the pointwise functions.** Unlike the fixed-level statement used in
   `KPCoverFrechetContinuationReduction`, the hypothesis gives no domain on which all the
   functions `ν ↦ E₁ ν g` are meromorphic; its domains depend on the chart. Evaluation at a
   point `g` of the cover is a continuous linear form on `UniformGrowthFrechetSpace`
   (`UniformGrowthFrechetSpace.evalCLM`, with `UniformGrowthFrechetSpace.evalCLM_apply`), so
   `hasLocalMeromorphicData_of_isMeromorphicOn` gives local meromorphic data
   (`HasLocalMeromorphicData`) for the family `g ↦ (ν ↦ E₁ ν g)` at every point, and the gluing
   theorem `exists_isMeromorphicOn_of_local` (module
   `Langlands.Analysis.Meromorphic.CoordinateGluing`) gives one set `Dom` on which every
   `ν ↦ E₁ ν g` is meromorphic.
5. **Agreement with `Eis` and conclusion.** By `isKPEisensteinContinuation_iff_character`,
   `E₁` continues the Kazhdan–Patterson Eisenstein series of the flat family through `f`; so
   does `ν ↦ Eis ν f`, with the threshold `1 + 2 ∑ₖ |l k|`
   (`isKPEisensteinDominant_of_isKPRegularParameter`). The identity theorem
   `IsKPEisensteinContinuation.eqOn` gives `E₁ = Eis · f` on the open dense set `Dom ∩ U`, and
   `IsKPFrechetMeromorphic.congrOn` transfers the Fréchet form from `E₁` to `ν ↦ Eis ν f`.

The hypothesis is the statement over all finite central coverings because the restricted
statement quantifies over arbitrary cocycle data `D`. The Kazhdan–Patterson instance
`KPCoverEisensteinInstanceStatement` (module
`Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance`) concerns the cover built from
the Hilbert-symbol datum only, and so does not give the restricted statement for arbitrary `D`.

## Use of `KPCoverFrechetContinuationStatement` in the Library's reductions

Three modules take `KPCoverFrechetContinuationStatement` as a hypothesis:
`KPEisensteinCenterCharacterReduction` (in `kpEisensteinCenterCharacter_of_inputs`),
`KPEisensteinLocalRegularizationReduction` (in `kpEisensteinLocalRegularization_of_inputs`) and
`KPEisensteinJetCuspidalComponentReduction` (in `kpEisensteinJetCuspidalComponent_of_inputs`).
Each proof applies the hypothesis only to the section `f` for which its conclusion is asserted:
the centre character proof once, to get the Fréchet continuation of `ν ↦ Eis ν f` that feeds
`envelopingDerivative_eq_of_frechet`; the local regularization proof once, at the parameter
`ν₁` of its conclusion; the jet cuspidal component proof at every parameter, to make local
numerators of the integral of `ν ↦ Eis ν f` against `genuineEisensteinSeries σ P χ` over
`F₀`, and again at `ν₀`. The conclusions `KPEisensteinCenterCharacterStatement`,
`KPEisensteinLocalRegularizationStatement` and `KPEisensteinJetCuspidalComponentStatement`
quantify over all `f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω`, the smooth sections of
finite level, which need not be finite under the archimedean compact subgroup. So all three
reductions use sections that are not `K_∞`-finite, and only at that point: when their
conclusion is asserted for such a section. With their conclusions read for `K_∞`-finite sections
only, the three proofs apply the hypothesis to `K_∞`-finite sections only, where
`KPCoverFrechetContinuationKFiniteStatement` gives it.

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024), pp.187–234, Theorem 2.3 (1), p.191, and the Corollary of §8.6, p.226.
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein-published`.
