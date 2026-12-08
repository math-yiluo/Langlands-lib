# Proof of the reduction of the finite-origin phase lift

Module `Langlands.Correspondence.Laumon.LocalFourierOriginPhaseLiftReductionProof`. It imports
`LocalFourierOriginPhaseLiftAssembly` and `LocalFourierChartComparisonNaturality`.

## Main result

`localFourierOriginPhaseLiftReduction` proves `LocalFourierOriginPhaseLiftReductionStatement`
(module `LocalFourierOriginPhaseLiftInputs`). That statement says that five inputs together imply
`LocalFourierOriginPhaseLiftStatement`:

- the natural identification of the generic monodromy at `∞'` with the nearby stalk
  (`InfiniteFourierTargetMonodromyNaturalStatement`),
- the singular points of `𝔾_m` on the chart at `∞'` (`InfiniteFourierGmSingularPointsStatement`),
- Laumon's chart comparison for arbitrary morphisms of source complexes
  (`LocalFourierChartFunctorialComparisonStatement`),
- Laumon's chart comparison (2.4.2.1) on the three pointed charts
  (`LocalFourierChartComparisonStatement`),
- the local Fourier transforms of tame inputs (`LocalFourierTameVanishingStatement`).

The conclusion `LocalFourierOriginPhaseLiftStatement` is the finite-origin phase `(0, ∞')` of the
Fourier transform at `∞'` as a lisse lift (Laumon 1987, Proposition (2.3.3.1) and Lemme
(2.4.2.1)). For `ψ ≠ 1`, a compatible system `S`, functors `K` (perverse bounded constructible
complexes on the affine line with lisse cohomology sheaves on `𝔾_m` and tame `𝓗⁻¹(K X)|η_∞`) and
`V` (lisse sheaves on `η₀`), and a natural map `q : K|_{T₀}[-1] ⟶ j₀! V` whose cones are pulled
back from `Spec k`, the functor `X ↦ 𝓗⁻¹(𝓕ψ(K X))|η'_∞'` lifts the local Fourier transform
`F^(0,∞')` on the inputs `V`.

## Proof

The proof introduces the five inputs and the data of the target statement and applies
`localFourierOriginPhaseLift_of_chartNaturality` (module `LocalFourierOriginPhaseLiftAssembly`).
That theorem proves the conclusion from the five inputs, `ψ ≠ 1` and one more hypothesis: the
naturality of the chart comparison at the phase `(0, ∞')` after pullback to the closed pair
`localFourierStrictPoint k`. The proof discharges this hypothesis with
`localFourierChartComparison_naturality ℓ ψ .zeroInfinity` (module
`LocalFourierChartComparisonNaturality`), which proves that naturality for every phase. The two
statements have the same arguments in the same order, so each argument of the hypothesis is passed
on unchanged.
