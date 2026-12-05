# Inputs of the finite-origin phase at \(\infty'\) as a natural lisse lift

This module states two propositions and does not prove them:
`InfiniteFourierTargetMonodromyNaturalStatement`, the identification of
the generic monodromy at \(\infty'\) of a Fourier transform with a nearby
stalk, natural in the input, and
`LocalFourierOriginPhaseLiftReductionStatement`, which derives
`LocalFourierOriginPhaseLiftStatement` (module `LocalFourierOriginPhaseLift`)
from it and four propositions of the Library. It proves one lemma,
`infiniteFourierTargetMonodromy_of_natural`.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## Laumon's functoriality

Fix a finite field \(k\), a prime \(\ell\) different from its
characteristic and an additive character \(\psi\) of \(k\) with values in
\(\overline{\mathbf Q}_\ell^\times\). Laumon's Proposition (2.3.3.1)(iii),
printed p. 161, writes the generic monodromy at \(\infty'\) of the
transform \(K'\) of a perverse \(K\) as a sum of local contributions, by
"un isomorphisme fonctoriel en \(K\)". Its proof starts from the
\(G_{\infty'}\)-module \(K'_{\bar\eta_{\infty'}}\), the stalk of the
transform at the geometric generic point of the henselian trait
\(S_\infty\) at \(\infty'\). The nearby cycles of a complex on \(S_\infty\)
for the identity of \(S_\infty\) have this stalk as their stalk at the
geometric special point \(\bar s\): SGA 7 XIII, Proposition (2.1.4),
printed p. 100, gives \((R\Psi K)_{(\bar x,\bar\eta)} =
R\Gamma(X_{(\bar x)} \times_{S^{nr}} \bar\eta, K)\), and for
\(X = S_\infty\) the scheme \(X_{(\bar x)} \times_{S^{nr}} \bar\eta\) is
\(\bar\eta\) itself. This identification is functorial in the complex.

`InfiniteFourierTargetMonodromyStatement` (module
`LocalFourierGlobalMonodromyInputs`) states the identification for each
input separately, as the existence of an isomorphism. The lisse lift of
`LocalFourierOriginPhaseLiftStatement` is natural in its input, so a
proof of it through the stationary phase needs the identification as a
natural family. `InfiniteFourierTargetMonodromyNaturalStatement` states
this family.

## The natural identification

`InfiniteFourierTargetMonodromyNaturalStatement` quantifies over every
finite field \(k\), every prime \(\ell\) different from its characteristic,
every additive character \(\psi\) (the trivial one included) and every
degree \(n\). Write \(\mathcal F_\psi\) for
`boundedConstructibleArithmeticFourier k ℓ ψ` and \(H_n\) for
`lineEndCohomologyFunctor k ℓ .dualInfinity n`; the value of \(H_n\) at a
complex \(L\) on the affine line is the pullback of the cohomology sheaf
\(\mathcal H^n L\) to the punctured henselian trait at \(\infty'\)
(`lineEndCohomologyFunctor_obj`). The proposition asserts a family
\(\theta\) indexed by bounded constructible complexes \(K\) on the affine
line, with three properties.

1. Each \(\theta_K\) is a linear isomorphism from the field monodromy
   (`fieldMonodromyRepresentation` for `endGenericClosure k`) of
   \(H_n(\mathcal F_\psi K)\) onto the scalars
   (`localFourierStalkScalars`) of degree \(n\) of the stalk at \(\bar s\)
   (`finiteFourierTargetPoint k`) of the nearby cycles
   `infiniteFourierTargetNearbyCycles ℓ ψ K`. These are the nearby cycles,
   for the identity of the trait at \(\infty'\), of the restriction
   `infiniteFourierTargetComplex ℓ ψ K` of the compactified transform to
   that trait.
2. Each \(\theta_K\) intertwines the Galois action on the field monodromy
   with the arithmetic action `rationalPointStalkAction` of the
   nearby-cycles action `nearbyCyclesAction`, in the sense of
   `IsLocalFourierStalkIdentification`.
3. The family is natural. For every morphism \(g : K \to K'\) and every
   \(x\), \(\theta_{K'}\) of the stalk map (`lisseStalkMap`) of
   \(H_n(\mathcal F_\psi g)\) at \(x\) equals the image of
   \(\theta_K(x)\) under the map of nearby stalks induced by \(g\). That
   map is degree \(n\) of the point-complex map (`pointComplexMap`) of the
   pullback to \(\bar s\) of the nearby cycles of the pullback along
   `strictChartProjection` of `infiniteFourierTargetComplexMap ℓ ψ g`,
   passed through `localFourierStalkScalars`.

The first two clauses, at a fixed \(K\), are those of
`InfiniteFourierTargetMonodromyStatement`: the lisse sheaf
\(H_n(\mathcal F_\psi K)\) is by definition
`infinityEndLisseSheaf k ℓ (𝓕ψ K) n`. The lemma
`infiniteFourierTargetMonodromy_of_natural` proves accordingly that
`InfiniteFourierTargetMonodromyNaturalStatement` implies
`InfiniteFourierTargetMonodromyStatement`, by taking \(\theta_K\) at each
input.

## The reduction

`LocalFourierOriginPhaseLiftReductionStatement` states that five
propositions together imply `LocalFourierOriginPhaseLiftStatement`, in its
universes `u`, `v` and `w`:

- `InfiniteFourierTargetMonodromyNaturalStatement`, above;
- `InfiniteFourierGmSingularPointsStatement` (module
  `LocalFourierGlobalMonodromyInputs`): the singular points of
  \(\mathbb G_m\) in the special fibre of the chart at \(\infty'\) are the
  images of the closed pairs \((0,\infty')\) and \((\infty,\infty')\);
- `LocalFourierChartFunctorialComparisonStatement` (module
  `LocalFourierOriginPhaseInputs`): Laumon's chart comparison (2.4.2.1),
  printed p. 162, for an arbitrary morphism of source complexes;
- `LocalFourierChartComparisonStatement` (module `LocalFourierComparison`):
  the chart comparison (2.4.2.1) on the three pointed charts;
- `LocalFourierTameVanishingStatement` (module `LocalTameFourier`): the
  local Fourier transform \(\mathcal F^{(\infty,\infty')}_\psi\) of a tame
  input vanishes (Laumon (2.5.3), printed pp. 165–167).

The intended argument follows Laumon's proof of (2.3.3.1)(iii) and
(2.4.2.1). The natural identification turns the generic monodromy at
\(\infty'\) into the nearby stalk at \(\bar s\). The stationary phase
`FourierInfinityStationaryPhaseStatement` (module `StationaryPhase`,
proved with its naturality clause in the Library) and the singular points
of \(\mathbb G_m\) split this stalk into the contributions of
\((0,\infty')\) and \((\infty,\infty')\). The chart comparison at
\((\infty,\infty')\) and tame vanishing remove the second. The
functorial chart comparison at \((0,\infty')\), applied to the natural
map \(q\) of the target statement, identifies the first with
\(\mathcal F^{(0,\infty')}_\psi(V)\). This module states the reduction
and does not prove it.
