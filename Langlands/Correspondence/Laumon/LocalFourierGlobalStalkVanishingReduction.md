# Vanishing of the stalk at \((\infty,\infty')\) from the chart comparison

In the proof of Laumon 1987, (2.5.5), printed p. 168, the generic
monodromy at \(\infty'\) of the transform of \(j_!F[1]\) is a sum of two
stalks of vanishing cycles, at the images of the closed pairs
\((0,\infty')\) and \((\infty,\infty')\). By Lemme (2.4.2.1)(iii), printed
p. 162, the second is \(F^{(\infty,\infty')}(F|_{\eta_\infty})\). By (2.5.3),
pp. 165–167, it vanishes when \(F\) is tame at \(\infty\). This module
states this deduction as a proposition and proves it:
`LocalFourierChartComparisonStatement` (the Library form of Lemme
(2.4.2.1)) and `LocalFourierTameVanishingStatement` (the Library form of
(2.5.3)) imply `LocalFourierInfinityInfinityGlobalVanishingStatement`,
stated in `LocalFourierGlobalMonodromyInputs`.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## Declarations

Throughout, \(k\) is a finite field, \(\ell\) a prime different from its
characteristic, \(\Lambda\) = `Profinite.padicAlgClRingObj ℓ` and \(\psi\)
an additive character of \(k\).

- `nonempty_localFourierGlobalStalkIso_of_chartComparison ℓ ψ φ hChart`:
  under `LocalFourierChartComparisonStatement`, there is a
  `LocalFourierSystem k`. Moreover, for the phase \(\varphi\), every
  bounded constructible \(K\) on \(A\), every lisse \(V\) on the punctured
  trait and every representative `LocalFourierRepresentative ℓ K V φ`,
  degree \(-1\) of the stalk at `localFourierGlobalStrictPoint k φ` of
  `localFourierGlobalVanishingCycles ℓ ψ φ K` is isomorphic to
  `localFourierStalk ℓ ψ φ (localFourierInput ℓ V)`.
  Proof: the chart comparison gives an invertible
  `localFourierChartComparison` \(\Theta\) from the pullback of the global
  vanishing cycles to the strict special fibre of the local chart, to the
  local vanishing cycles shifted by \(2\). The isomorphism is the composite
  of three maps. The first is the derived pullback of \(\Theta\) to the
  closed pair, after `leftDerivedUpperStarCompOfEq` for
  `localFourierStrictPoint_comp`. The second is the stalk shift
  `pointStalkShiftIso` by \(2\). The third is the degree shift from
  \(H^{-1}(-[2])\) to \(H^{1}\). This repeats a private lemma of
  `LocalFourierInfinityFactors`, which other modules cannot import.
- `LocalFourierInfinityInfinityGlobalVanishingReductionStatement`: the
  implication `LocalFourierChartComparisonStatement →
  LocalFourierTameVanishingStatement →
  LocalFourierInfinityInfinityGlobalVanishingStatement`, all in universe
  `u`.
- `localFourierInfinityInfinityGlobalVanishingReduction`: proof of that
  implication. Let \(\psi \ne 1\) and \(F\) a lisse sheaf on
  \(\mathbb G_m\) tame at \(\infty\) (`IsTameLisseAt k ℓ .infinity F`).
  The restriction of `zeroExtendedShift k ℓ F` to the punctured trait at
  \(\infty\) is \(F|_{\eta_\infty}[1]\)
  (`zeroExtendedShift_puncturedInfinityIso`). This is a representative for
  the phase \((\infty,\infty')\). By the previous item, degree \(-1\) of
  the global stalk at \((\infty,\infty')\) is isomorphic to
  `localFourierInfinityInfinity ℓ ψ (F.upperStar ℓ (puncturedEndToGm k .infinity))`.
  The last clause of `LocalFourierTameVanishingStatement`, for the system
  supplied by the chart comparison, says that this module is zero. Its
  hypothesis that the input is tame (`IsTameEndLisse`) is the definition
  of `IsTameLisseAt k ℓ .infinity F`.
