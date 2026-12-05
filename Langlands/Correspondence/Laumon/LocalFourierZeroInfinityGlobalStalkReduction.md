# The stalk at \((0,\infty')\) from the chart comparison

In the proof of Laumon 1987, (2.5.5), printed pp. 167–168, the generic
monodromy at \(\infty'\) of the transform of \(j_!F[1]\) is a sum of two
stalks of vanishing cycles, at the images of the closed pairs
\((0,\infty')\) and \((\infty,\infty')\). By Lemme (2.4.2.1)(i), printed
p. 162, an isomorphism \(\pi^*K \cong V_![1]\) on the trait at the
origin induces an isomorphism of the pullback of the global vanishing
cycles of \(K\) with the local vanishing cycles of \(V\) shifted by
\(2\). For \(K = j_!F[1]\) and \(V = F|_{\eta_0}\), degree \(-1\) of the
first stalk is therefore \(F^{(0,\infty')}(F|_{\eta_0})\) (Définition
(2.4.2.3), p. 163), compatibly with the arithmetic actions. This module
states this deduction as a proposition and proves it:
`LocalFourierChartComparisonStatement` (the Library form of Lemme
(2.4.2.1)) implies `LocalFourierZeroInfinityGlobalStalkStatement`,
stated in `LocalFourierGlobalMonodromyInputs`.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## Declarations

Throughout, \(k\) is a finite field, \(\ell\) a prime different from its
characteristic, \(\Lambda\) = `Profinite.padicAlgClRingObj ℓ` and \(\psi\)
an additive character of \(k\).

- `zeroExtendedShiftOriginRepresentative ℓ F V a`: for a lisse sheaf
  \(F\) on \(\mathbb G_m\), a lisse \(V\) on the punctured trait at the
  origin and an isomorphism `a : F.upperStar ℓ (puncturedEndToGm k .zero) ≅ V`,
  a `LocalFourierRepresentative ℓ (zeroExtendedShift k ℓ F) V .zeroInfinity`,
  that is, an isomorphism of the restriction of \(j_!F[1]\) to the trait
  at the origin with \(j_!V[1]\). It is the composite of
  `zeroExtendedShift_originTraitIso ℓ F`, which identifies that
  restriction with \(j_!(F|_{\eta_0})[1]\), and the image of `a` under
  the inclusion of lisse sheaves, the equivalence with condensed
  modules, the complex in degree \(0\), the extension by zero along the
  open immersion of the punctured trait and the shift by \(1\).
- `LocalFourierZeroInfinityGlobalStalkReductionStatement`: the
  implication `LocalFourierChartComparisonStatement →
  LocalFourierZeroInfinityGlobalStalkStatement`, both in universe `u`.
- `localFourierZeroInfinityGlobalStalkReduction`: proof of that
  implication. Let \(\psi \ne 1\), \(F\) a lisse sheaf on
  \(\mathbb G_m\), \(V\) a lisse sheaf on the punctured trait at the
  origin and `a : F.upperStar ℓ (puncturedEndToGm k .zero) ≅ V`.
  `LocalFourierChartComparisonStatement` for the phase \((0,\infty')\)
  gives a system `S` on the global chart with `S.IsSystem`, a
  `LocalFourierSystem` `T`, a kernel identification `bc`, and, for the
  input `zeroExtendedShift k ℓ F`, an exchange map `t`. For the
  representative `zeroExtendedShiftOriginRepresentative ℓ F V a` it then
  gives a map `θ` (with `IsChartVanishingShift`) such that the comparison
  `localFourierChartComparison ℓ ψ .zeroInfinity T bc (zeroExtendedShift k ℓ F) _ t θ`
  is invertible and satisfies `IsLocalFourierChartEquivariant` for `S`
  and `T`. The proof takes `S`, `T` and the isomorphism
  `localFourierStalkComparisonIso` of this comparison. It maps degree
  \(-1\) of the stalk of the global vanishing cycles at
  `localFourierGlobalStrictPoint k .zeroInfinity` onto
  `localFourierStalk ℓ ψ .zeroInfinity (localFourierInput ℓ V)`, which is
  `localFourierZeroInfinity ℓ ψ V`. The intertwining of
  `localFourierGlobalStalkAction` with `localFourierZeroInfinityAction ℓ ψ T V σ`
  for every \(\sigma\) is `localFourierStalkComparisonIso_comm`. The
  invertibility of the comparison is passed to both lemmas as an
  explicit argument.
