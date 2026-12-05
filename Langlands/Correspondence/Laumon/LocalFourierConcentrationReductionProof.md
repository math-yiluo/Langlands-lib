# Laumon's Proposition (2.4.2.2) from its inputs

The module `Langlands.Correspondence.Laumon.LocalFourierConcentrationReductionProof` proves
`LocalFourierConcentrationReductionStatement`
([statement](LocalFourierConcentrationReductionStatement.md)) as
`Langlands.Henniart.Laumon.localFourierConcentrationReduction`. The statement says that the five
inputs

- `LocalFourierChartComparisonStatement` (Laumon (1987), Lemme (2.4.2.1), printed p. 162),
- `FourierFiniteVanishingCyclesStatement` (the finite chart calculation (2.3.2.1), printed
  pp. 159–160),
- `FourierInfinityStationaryPhaseStatement` (the stationary phase at infinity (2.3.3.1), printed
  p. 161),
- `AdicNearbyVanishingStalkStatement` (continuity of the nearby and vanishing stalks on charts of
  finite type),
- `LocalFourierRepresentativeStatement` (global representatives of the local inputs)

imply `LocalFourierConcentrationStatement` (Laumon (1987), Proposition (2.4.2.2), printed p. 163):
for `ψ ≠ 1` there is a local system `S` such that for every phase `φ` and every lisse `V` on the
punctured trait, `IsLocalFourierConcentrated ℓ ψ φ S V` holds.

## The proof

Take for `S` the local system `T` that `LocalFourierChartComparisonStatement` provides for the phase
`(0,∞')`. It is chosen before the phase and the input. Fix `φ` and `V`.

1. `LocalFourierRepresentativeStatement` gives a bounded constructible `K` on `𝔸¹_k` with perverse
   Weil realization, lisse cohomology sheaves on `𝔾_m`, and a representative
   `e : LocalFourierRepresentative ℓ K V φ`.
2. `LocalFourierChartComparisonStatement` for `φ` gives a compatible system `Sg` on the global
   chart, a local system `T`, a kernel identification `bc`, and for `K` an exchange `t`. For `V`
   and `e` it gives a shift comparison `θ` such that
   `Θ = localFourierChartComparison ℓ ψ φ T bc K (e.shiftedSourceIso ℓ).hom t θ` is invertible and
   `IsLocalFourierChartEquivariant ℓ ψ φ Sg T K _ Θ` holds.
3. `FourierFiniteVanishingCyclesStatement` for `κ = k` and `a = 0` gives, for the perverse `K`, the
   vanishing of the stalk cohomology of the vanishing cycles of the chart at `0'` at
   `finiteFourierInfinityStrictPoint k 0` outside degree `−1`, and through
   `IsFiniteFourierStalkComparison` the vanishing of these vanishing cycles on `A × s̄'`.
4. `FourierInfinityStationaryPhaseStatement` (with `ψ ≠ 1`) gives the vanishing of the stalk
   cohomology of the vanishing cycles of the chart at `∞'` outside degree `−1` at every point over
   the special point of the target. Through `IsInfiniteFourierStationaryPhase` with the open
   `U = 𝔾_m`, on which the cohomology sheaves of `K` are lisse by step 1, it also gives the
   vanishing of these vanishing cycles on `𝔾_m × s̄'`.
5. `isLocalFourierConcentrated_of_globalStalk` (module
   `Langlands.Correspondence.Laumon.LocalFourierConcentrationOfComparison`), applied to `S`, `Sg`,
   `T`, `K`, `V`, `Θ` and the equivariance, concludes. Its hypotheses come from module
   `Langlands.Correspondence.Laumon.LocalFourierConcentrationPhases`:
   - the support hypothesis is `isZero_localFourierGlobalVanishingCycles_puncturedSpecial`, with
     steps 3 and 4;
   - the bounded constructibility is `boundedConstructible_localFourierGlobalStalk`;
   - the degree hypothesis is `isZero_localFourierGlobalStalkCohomology`, with steps 3 and 4;
   - the continuity is `isContinuousFiniteModelStalk_localFourierGlobalStalk`, with
     `AdicNearbyVanishingStalkStatement`, `Sg` and its `IsSystem` property, and
     `isZero_localFourierGlobalKernel_specialStalk`.

## Supporting modules

- `Langlands.Tactic.CongrMemo`: the tactic `congr_memo`, which closes goals in the Library's form
  with terms built by generic lemmas, by a congruence proof that is cheap for the kernel.
- `Langlands.Correspondence.Laumon.PointStalkDetection`: vanishing of cohomology sheaves at a
  separably closed point from the stalk cohomology.
- `Langlands.Correspondence.Laumon.VanishingCyclesActionUniqueness`: two compatible actions agree
  on the stalk at a rational point where the special stalk vanishes.
- `Langlands.Correspondence.Laumon.PointStalkActionTransport`: naturality and shift compatibility
  of the stalk actions, and invariance of continuity under isomorphism.
- `Langlands.Correspondence.Laumon.LocalFourierStalkTransport`: the semilinear transports along
  equivariant comparisons and shifts.
- `Langlands.Correspondence.Laumon.LocalFourierStalkComparison`: the degree-one local stalk as the
  degree `−1` global stalk, with the actions.
- `Langlands.Correspondence.Laumon.LocalFourierSpecialFibre`: the strict special fibre of the local
  chart as the union of the punctured special fibre and the closed pair, and the image of the
  punctured special fibre in the global charts.
- `Langlands.Correspondence.Laumon.LocalFourierConcentrationOfComparison`: the deduction from the
  global stalk.
- `Langlands.Correspondence.Laumon.LocalFourierConcentrationPhases`: the global facts for each
  phase.

## Remarks

The proof uses `ψ ≠ 1` only through `FourierInfinityStationaryPhaseStatement`, which assumes
it. In Laumon's argument the degree and support conclusions at the global charts also rest on the
acyclicity of the kernels on the charts and on the isolated summand of the nearby cycles.
`FourierFiniteVanishingCyclesStatement` and `FourierInfinityStationaryPhaseStatement` state these
conclusions directly, so the proof does not use those results separately.
