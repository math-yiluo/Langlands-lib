# Transfer of a Harris discrete-series summand to the identity component

`Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentTransfer`

## Result

`harrisIdentityComponentTransfer` proves
`Langlands.RealReductive.Bridge.HarrisIdentityComponentTransferStatement D C` (module
`Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentDescentStatement`). The
universes `u v w h` are free and there are no hypotheses beyond the statement's own data `D C`.

Notation, as in the statement:

- `G = D.rationalInvolution.Points ℝ`, `G₁ = normOne σ` (the slice `|ν| = 1`), `H = ker ν`.
- `G⁰` is the identity component of `G`, and `R° = (harrisSimilitude D C).identityComponent`.
- `e = harrisIdentityComponentZeroGroupEquiv D C : ⁰G° ≃ H`.

Fix a character `χ` of the centre of `G` and a Haar measure `μ` on `G₁`. Let `P` be a Harris
discrete series (`P.IsDiscreteSeries μ`) with central character `χ⁻¹`, and `S` an irreducible
`(𝔤, K∞)`-submodule of its compact-finite vectors. `W = harrisSummandClosure P S` is the Hilbert
closure of `S`, and `π = harrisIdentityComponentRepresentation P _ _ S _ _` is the action of `G⁰`
on `W`. `μ₀ = harrisIdentityComponentZeroMeasure D C μ` is the transported Haar measure on
`⁰G°`. The theorem gives the four conclusions below, with the character
`η = harrisIdentityComponentSplitCharacter D C χ`, which is `a ↦ χ(a)` on the split component
of `R°`.

## Proof

### 1. Irreducibility

`isIrreducible_harrisIdentityComponentRepresentation`. The Library theorem
`isTopologicallyIrreducible_harrisSummandAction` shows that the multiplier-one action
`harrisSummandAction` of `H` on `W` is topologically irreducible. Its proof compares the closed
invariant subspaces of `W` with the `(𝔤, K∞)`-submodules of `S`, through orthogonal projections
and the derivatives of the action, which is the correspondence of Wallach (1988), Chapter 3.
Since `H ⊆ G⁰` (`multiplier_ker_subset_connectedComponent`) and both actions are the operators
of `P` on `W`, a closed `G⁰`-invariant subspace of `W` is `H`-invariant, hence `⊥` or `⊤`.

### 2. Square integrability on `⁰G°`

`isDiscreteSeries_harrisIdentityComponentRepresentation`. Unitarity on `⁰G°` holds because
`P` is unitary on `G₁ ⊇ H`. For the coefficients, let `v` be finite under the Cartan fixed
subgroup `(R°).maximalCompact`.

- `harrisSimilitude_cartan_eq_of_mem_harrisCompactFactor`: every element `k` of the compact
  factor `harrisCompactFactor D C = K∞ ∩ ker ν` is fixed by the Cartan involution of
  `harrisSimilitude D C`. On the algebra coordinate this involution is
  `g ↦ ν(g)⁻¹ h(-i) g h(i)` (`similitudeReal_cartan_fst_eq_smul`), `k` commutes with `h(-i)`,
  and `ν(k) = 1`.
- `mem_identityComponent_maximalCompact_of_mem_harrisCompactFactor`: as `k ∈ H ⊆ G⁰`, `k` lies
  in `(R°).maximalCompact` (`coe_identityComponent_cartan`).
- `isFiniteVector_harrisSummandCompactAction_of_mem_kFiniteVectors`: the orbit span of `v` under
  the compact factor lies in its orbit span under `(R°).maximalCompact`, so `v` is finite for
  `harrisSummandCompactAction`.

`memLp_harrisSummandAction` then puts the coefficient `g ↦ ⟪v, π(g) w⟫` in `L²` on `H` for the
restricted measure `μ.comap (harrisMultiplierOneInclusion D)`. The measure `μ₀` is the image of
this measure under the homeomorphism `e⁻¹`, so `MeasurableEquiv.memLp_map_measure_iff` gives
square integrability on `⁰G°`. Borel–Wallach (2000), §0.2.8, and Wallach (1988), §1.8.2,
give the background on square integrability modulo the centre.

### 3. The split character

`harrisIdentityComponentSplitCharacter_spec`.

- `coe_mem_harrisSimilitude_splitComponent`: an element `exp X` of the split component of `R°`
  is in the split component of `harrisSimilitude D C`. The two groups have the same Lie algebra
  (`identityComponent_lieAlgebra`), the same involution `†` and the same exponential. By
  `mem_harrisSimilitude_splitComponent` it is a positive real scalar
  (`exists_harrisIdentityComponentSplitCentral_eq`), central in `G`
  (`harrisSimilitude_splitComponent_le_center`, `harrisIdentityComponentSplitCentral`).
- The central character gives `π(a) x = η(a)⁻¹ x` on `W`.
- For a nonzero `x ∈ P.Space` (`P` is irreducible, so its space is nontrivial),
  `η(a)⁻¹ = ⟪x, P(a) x⟫ / ⟪x, x⟫`, which is continuous in `a` by joint continuity of `P`. Hence
  both `a ↦ η(a)⁻¹` and `a ↦ η(a)` are continuous, and `η` is continuous (`Units.continuous_iff`).

### 4. Regular character functions

Harris test functions restrict to test functions of `R°`:

- `restrict_mem_testFunction`: the restriction to `G⁰` of a Harris test function `f`
  (`KottwitzReal.TestFunction σ χ`) lies in `RealReductive.TestFunction R° η`.
- Smoothness: `f` is near each point a smooth function of the linear coordinates of
  `ℝ ⊗[ℚ] A` (`IsSmoothReal`). These coordinates are a continuous linear function of the
  realization `g ↦ toUnits g`, which is smooth for the exponential charts of `R°`
  (`contMDiff_coe_toUnits`). The argument is that of `contMDiff_of_isSmoothReal`.
- `hasCompactSupport_restrict`: `f` has compact support on `G₁`, and `⁰G° ≃ H → G₁` is a closed
  embedding (`isClosedEmbedding_harrisIdentityComponentZeroGroup_normOne`), since `H` is the
  open and closed set `{ν = 1}` of `G₁`.
- `restrict_equivariant`: on a positive scalar `a = r`, `f(r g) = χ(r) f(g)` is the equivariance
  of `f`.

`isMultiplierOneRegularCharacter_of_isRegularCharacterFunction`: let `Θ` be a regular
character function of `π` for `η` and `μ₀` (`IsRegularCharacterFunction`). Then
`g ↦ Θ(e⁻¹ g)` satisfies `IsMultiplierOneRegularCharacter D C (harrisSummandAction …) μ χ`.

- Continuity on `{g ∈ H | IsRegularSemisimple D C g}`: `Θ` is continuous on the regular set of
  `R°`, and a Harris regular semisimple point is regular for `R°`
  (`isRegular_harrisIdentityComponent_of_isRegularSemisimple`, module
  `Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentRegular`).
- Integrability and trace: for a Harris test function `f`, apply the two clauses of
  `IsRegularCharacterFunction` to its restriction. Since `μ₀` is the image of
  `μ.comap (harrisMultiplierOneInclusion D)` under the measurable equivalence `e⁻¹`,
  `integrable_map_equiv` and `integral_map_equiv` turn integrability and the integrals over
  `⁰G°` into integrability and the integrals over `H`. `π(e⁻¹ g)` and
  `harrisSummandAction … g` are the same operator of `P` on `W`. So the trace-class operator
  given by `HasTraceOn` for `π` is the operator required by `ClozelRealPlace.HasTrace` for the
  multiplier-one action, with the same trace `∫_H f(g) Θ(e⁻¹ g)`. The clause restricting `f` to
  test functions supported on `ν = 1` is not needed.

### Assembly

`harrisIdentityComponentTransfer` fixes the instance `Module.Finite ℚ A` of `D.finite_rat` and
combines the four parts, with `η = harrisIdentityComponentSplitCharacter D C χ`.

## Sources

- Harish-Chandra, *Discrete series for semisimple Lie groups. II*, Acta Math. 116 (1966),
  `harish-chandra-1966-discrete-series-ii`, §41, Theorem 16, p. 96: the character formula that
  `HarrisIdentityComponentDescentStatement` carries from `G⁰` to `H`.
- N. Wallach, *Real Reductive Groups I* (1988), `wallach-1988-real-reductive-groups-i`, Chapter 3
  (admissible representations and their `(𝔤, K)`-modules) and §1.8.2 (square integrability modulo the centre).
- A. W. Knapp, *Representation Theory of Semisimple Groups* (1986),
  `knapp-1986-representation-theory-semisimple-groups`, Chapter VIII (`K`-finite vectors and
  irreducibility) and Chapter X (characters given by locally integrable functions).
