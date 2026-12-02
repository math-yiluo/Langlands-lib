# Reduction of the Eisenstein truncation estimate to its analytic inputs

Theorem 7.1 of P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics
**426** (2023), 109107 (journal pp. 25–26) compares, for the Eisenstein series
\(E(\lambda)=E(\varphi,\lambda)\) of \(\varphi\in\mathcal A^2_P(G)\) at imaginary \(\lambda\) and a
test form \(\Phi\), the integral \(\Omega^T_{P_0}(E(\lambda),\Phi)^Z\) over the characteristic region
of a cutoff \(T\) with the regularized pairing \(\omega^T_{P_0}(E(\lambda),\Phi)^Z\). The Library
states it as `EisensteinTemperedTruncationEstimateStatement` (module
`Langlands.Global.AdelicEisensteinTemperedTruncationEstimate`). The module
`Langlands.Global.AdelicSiegelCompactTruncationInduction` proves
(`eisensteinTemperedTruncationEstimate_of_siegelInductionStep`) that this statement follows from
`SiegelCompactTruncationInductionStepStatement`: by strong induction on the number of simple
relative roots it suffices to prove the comparison for every proper standard source \(P\ne G\) in
positive relative rank, assuming the comparison for the intrinsic standard families of all proper
standard Levi subgroups. The two base cases, relative rank zero
(`truncationEstimateAt_of_rankZero`) and the full source \(P=G\)
(`truncationEstimateAtSource_top_of_haarWeight`), are proved in the module
`Langlands.Global.AdelicCompactTruncationBaseCases`, which the induction module imports; the rank
induction applies them.

This module proves that inductive step, and hence the theorem, from four hypotheses:

1. `EisensteinWeakBruhatConstantTermStatement` (module
   `Langlands.Global.AdelicEisensteinWeakBruhatConstantTerm`): Delorme's (4.3) (journal
   pp. 16–17), the weak constant terms of a continued Eisenstein series as sums of continued
   relative Eisenstein terms with full source intersection;
2. `EisensteinImaginaryContinuationStatement` (module
   `Langlands.Global.AdelicSpectralTransformInputs`): continuations of Eisenstein series with a
   common domain of holomorphy containing the imaginary parameters (Bernstein–Lapid, Theorem 2.3
   (1); Lapid 2011, Proposition 6);
3. `ProperEisensteinNormOneOrthogonalityStatement` (module
   `Langlands.Global.AdelicProperEisensteinOrthogonalityStatement`): Delorme's (4.6) (journal
   pp. 17–18) on the norm-one quotient, the absolute convergence and vanishing of the pairing of a
   continued Eisenstein series from a proper parabolic at an imaginary parameter with every
   square-integrable automorphic form, on every split-central translate;
4. `EisensteinTruncationSourceHypothesesStatement`, defined here: four analytic inputs of
   Delorme's proof for every proper source, listed below as (e), (g), (m) and (a).

The module proves none of these four statements; the theorem
`eisensteinTemperedTruncationEstimateReduction` is the implication from them to
`EisensteinTemperedTruncationEstimateStatement`.

Delorme's proof of Theorem 7.1 runs in this order: Lemma 7.2 (journal p. 26), the comparable
increments of the discrepancy \(\Delta^T_{P_0}=\Omega^T_{P_0}-\omega^T_{P_0}\), proved on journal
pp. 26–30 from the decomposition of the characteristic region into shells, the pointwise
estimates (7.17), (7.18) (journal p. 27) and the induction hypothesis; the limit
\(\Delta^\infty_{P_0}\) and the bound (7.27) (journal p. 31); the distribution \(T_{\Phi,Z}\) given
by wave packets and Lemma 7.4 (its support \(S\) is finite, journal pp. 31–32); Lemma 7.5 (the
tested characteristic pairing tends to \(T_{\Phi,Z}(a)=0\) for tests supported off \(S\)), Lemma 7.6
(the tested regularized pairing tends to zero for tests supported in \(\mathcal H_c\)) and Lemma 7.7
(\(\Delta^\infty_{P_0}=0\) on \(\mathcal H_c\cap S^c\)), all on journal p. 32; and the end of the
proof (journal p. 32), which gives the analyticity of \(\omega^T_{P_0}\) on \(i\mathfrak a_P^*\) and
the bound by continuity and density. In the Library these steps are distributed as follows.

- `eisensteinLabelledPairingData` (module `Langlands.Global.AdelicEisensteinLabelledPairingData`)
  gives the labels \(\lambda\mapsto s\lambda-\mu\) of (7.12) (journal p. 25), the pairing data of
  the weak constant terms at every imaginary parameter, a holomorphic extension of the regularized
  pairing with local hyperplane presentations (Theorem 7.1 (i)) and the regularized limit of
  Lemma 7.6, from the on-axis inducing part of the weak constant terms
  (`OnAxisEqualLeviEisensteinInducingPartStatement`, module
  `Langlands.Global.AdelicOnAxisEqualLeviInducingPart`), which that module derives from
  hypotheses 1–3 and the Library theorem `intertwiningSquareIntegrableExpansion`.
- `eisensteinCentralContinuity` (module `Langlands.Global.AdelicEisensteinCentralContinuity`)
  gives the central covariance of \(E(\lambda)\) and \(\Phi\), and the continuity in the parameter
  and the integrability of the characteristic pairing.
- `eisensteinComparableIncrements` (module `Langlands.Global.AdelicEisensteinComparableIncrements`)
  is Lemma 7.2 in the form needed by the assembly, from hypotheses 1, 2, the induction hypothesis
  and the inputs (e), (g), (m).
- `testedTruncationLimitOfWavePackets` (module
  `Langlands.Global.AdelicTestedTruncationLimitOfPackets`) proves Lemma 7.5 from input (a) and
  combines it with the regularized limit into the tested limit of Lemma 7.7, on the generic region.
- `truncationAnalyticAssembly` (module `Langlands.Global.AdelicTruncationAnalyticAssembly`)
  derives the conclusion of Theorem 7.1 for one source from these inputs, as at the end of
  Delorme's proof.

## Notation

The notation is that of the pages of `Langlands.Global.AdelicEisensteinComparableIncrements`,
`Langlands.Global.AdelicEisensteinLabelledPairingData` and
`Langlands.Global.AdelicTestedTruncationLimitOfPackets`. In brief:

- `F` is a number field, `G` an affine group scheme over `Spec F` whose structure morphism is
  affine and locally of finite type, and `fam` a standard parabolic family of `G` (connected
  reductivity of `G`, the maximal split torus `fam.T`, relative roots and coroots, the standard
  parabolics \(P_I\) = `fam.p I` with Levi factors \(M_I\) = `fam.M I`, indexed by the standard
  indices `Idx`; `fam.bot` is the index of \(P_0\) and `fam.top` that of \(G\)). A standard index
  `J` is *proper* if `J ≠ fam.top` and *nonempty* if `J.val.Nonempty`. `low J` is the intrinsic
  standard family `fam.intrinsicStandardFamily J` of \(M_J\), and for `I ≤ J`,
  `fam.intrinsicStandardIndex J I hI` is the index of `low J` with the simple roots of `I`.
- `rho : MatrixRepresentation G (Fin N)` is a matrix representation, `hsmooth` a smooth structure
  of relative dimension `d` on `G`, `hcalc` an adelic differential commutator for it; `rhoM J`,
  `hsM J`, `hcM J` are their versions on \(M_J\). `IsClosedSubgroup rho` says that `rho` is a
  closed embedding.
- `K` is a subgroup of \(G(\mathbb A)\) with `hK : IsIwasawaCompact (fam.p fam.bot) K` (`K` compact
  and \(P_0(\mathbb A)K=G(\mathbb A)\)); `Kinf` is its inverse image in \(G(\mathbb A_\infty)\) and
  `KM J` its inverse image in \(M_J(\mathbb A)\).
- `C` are compact factors for the minimal parabolic, `IsRationalCovering C` is Delorme's pair of
  rational coverings (7.1) (journal p. 22), and `IsSiegelCovering … C T₀` says that
  \(G(\mathbb A)=P_1(F)\,S^{P_1}(T_0,\omega)\) for every standard parabolic \(P_1\).
  `fam.IsTruncationHaarWeight hK vol` says that `vol I > 0` and that the relative coroot
  coordinates carry `vol I` times the relative coroot product measure to the Haar measure of
  \(G(\mathbb A)^1\), for every `I`.
- `QG` is the norm-one quotient \(G(F)\backslash G(\mathbb A)^1\) (Delorme's \([G]^1\)) with the
  Haar measure `QHaar` = `normOneRationalQuotientHaarMeasure F G`; for a class \(q\),
  \(\dot q\) = `Quotient.out q` is the chosen representative in \(G(\mathbb A)^1\).
- `ec : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F (fam.P P)`,
  `e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P P)` and
  `eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)` are linear coordinates; `imaginarySlice x` is
  \((ix_1,\dots,ix_n)\). For a family `E` indexed by the complex parameters write
  \(E_x\) = `E (ec (imaginarySlice x))`.
- `fam.truncationSector eT δ` is the set of `t` with `eT.symm t` in the coroot span and
  \(\alpha(\mathrm{eT}^{-1}t)\ge\delta\lVert t\rVert\) for every simple relative root;
  `fam.IsRegularTruncationParameter R T` says that `T` lies in the coroot span with
  \(\alpha(T)\ge R\) for every simple relative root.
- `fam.characteristicShellPoints J hK C T₀ T S` is the set of norm-one points of the shell of `J`
  between the cutoffs `T` and `T + S`; \(w(g)\) is the norm of the minimal shell half-modulus
  `fam.minimalShellHalfModulus hK g` (\(\delta_{P_0}^{1/2}\) at the Iwasawa height of `g`).
- `fam.IsWeakConstantTerm hsmooth Kinf rho I f χ` says that \(\chi\) is a weak constant term
  \(f^w_{P_I}\) (Definition 3.7, journal p. 13). `fam.IsSquareIntegrableTwistDecomposition rho
  hsmooth hcalc hKI EI s φI` (with `hKI = fam.isIwasawaCompact_index hK I`; module
  `Langlands.Global.AdelicTruncatedEisensteinPairing`) says that every `φI λ`, \(\lambda\in s\),
  lies in \(\mathcal A^2_{P_I}(G)\) (`IsSquareIntegrableInducedForm` for \(P_I\)) and that the
  remainder `EI - ∑ λ ∈ s, hKI.parameterTwist (φI λ) λ` satisfies `IsSquareIntegrableOrthogonal`
  for `K` along `I` (Delorme's decomposition between (3.7) and Remark 3.9, journal p. 15).
  `fam.normalizedRelativeLeviSlice y k f` (module `Langlands.Global.AdelicNestedNormalizedPairing`)
  is the slice \(m\mapsto\delta_{P_J}^{1/2}(a_y m)^{-1}f(a_y\,m\,k)\) on \(M_J(\mathbb A)\),
  where \(a_y\) is the relative split point of `J` with coordinates `y`.
- `IsSquareIntegrableOrthogonal` (module `Langlands.Global.AdelicTemperedVanishingReduction`) for a
  compact subgroup \(K'\), an index \(L\) and a function \(\psi\) says: for every square-integrable
  inducing form \(\varphi\) of \(P_L\) and every point \(a\) of the positive split component of
  \(L\), the function \((k',m)\mapsto\varphi(a\,\dot m\,k')\,\overline{\psi(a\,\dot m\,k')}\) on
  \(K'\) times the norm-one rational quotient of \(M_L\) (\(\dot m\) the chosen representative) is
  integrable for the product of the Haar probability measure of \(K'\) and the quotient Haar
  measure, with integral zero (Delorme's pairing (3.7), journal p. 15, over
  \([M]^1\times K\), without its nonzero factor \(e^{-2\rho_P(X)}\)).
- `fam.IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK 1 E Φ e` says that the data
  `e : ∀ Q, fam.UnitaryPairingExpansion Q` are the finite-twist formulation of the exponential
  polynomials \(p_{P_Q}\) of journal p. 15 for the pair \((E,\Phi)\) at the unit central translate
  (module `Langlands.Global.AdelicTruncatedEisensteinPairing`).
- `fam.HasWeakShellRemainderData hK C eT Q T₀ R vol u v data δ B₀` (module
  `Langlands.Global.AdelicProperShellRemainderBounds`), for functions `u x`, `v` on `QG`, says:
  there are measurable functions `u₀ x`, `v₀` on \(P_Q(F)\backslash G(\mathbb A)^1\) and constants
  \(M,\varepsilon>0\), \(p\), \(B\ge0\), \(\varepsilon'>0\) such that for every \(x\in B_0\) and all
  `t`, `s` in `fam.truncationSector eT δ` with `eT.symm t` regular above `R` and
  \(\lVert s\rVert\le\lVert t\rVert\): at every shell point `g` of `Q` between `eT.symm t` and
  `eT.symm t + eT.symm s`, the values \(u_x[g]\), \(v[g]\) are at most
  \(w(g)M(1+\lVert t\rVert)^p\) in norm and their differences with \(u_{0,x}[g]_Q\), \(v_0[g]_Q\)
  are at most \(w(g)Me^{-\varepsilon\lVert t\rVert}\); and the integral of
  \(u_{0,x}\overline{v_0}\) over the lifted shell in \(P_Q(F)\backslash G(\mathbb A)^1\) (for the
  quotient Haar measure there), minus \(\sum_{I\le Q}\mathrm{vol}(I)\) times the relative face
  integrals of `data x I`, is at most \(Be^{-\varepsilon'\lVert t\rVert}\) in norm.

## The statements

**`EisensteinTruncationSourceHypotheses hK C rho hsmooth hcalc T₀ vol P E Φ ec eT`** (namespace
`Langlands.Global.StandardParabolicFamily`), for a family
`E : ComplexCharacterParameter F (fam.P P) → G(𝔸) → ℂ`, a function `Φ`, coordinates `ec` and
`eT`, a base point `T₀` and weights `vol`, is the conjunction of:

- (e) *orthogonality of the sliced remainders*: for every family
  `hKM : ∀ J, IsIwasawaCompact ((low J).p (low J).bot) (KM J)`, every proper nonempty `J`, every
  \(x\in\mathbb R^n\), every `I ≤ J`, every weak constant term `EI` of \(E_x\) along \(P_I\), every
  `s`, `φI` with `fam.IsSquareIntegrableTwistDecomposition rho hsmooth hcalc hKI EI s φI`, all
  `y : fam.relativeSimpleRoots J → ℝ` and `k ∈ K`, the function
  `fam.normalizedRelativeLeviSlice y k (EI - ∑ λ ∈ s, hKI.parameterTwist (φI λ) λ)` satisfies
  `(low J).IsSquareIntegrableOrthogonal (KM J) … (rhoM J) (hsM J) (hcM J)` along
  `fam.intrinsicStandardIndex J I hI` (the omitted argument is the compactness of `KM J` from
  `hKM J` for the parabolic of that index);
- (g) *pointwise bounds on the proper shells*: there is \(R_g\) such that for every
  \(\delta>0\), every bounded \(B_0\subseteq\mathbb R^n\) and every proper nonempty `J` there are
  \(M_b>0\), \(\varepsilon_b>0\) and \(p\in\mathbb N\) such that for every \(x\in B_0\), every weak
  constant term \(\chi\) of \(E_x\) and every weak constant term \(\chi_\Phi\) of \(\Phi\) along
  \(P_J\), all `t`, `s` in `fam.truncationSector eT δ` with `eT.symm t` regular above \(R_g\) and
  \(\lVert s\rVert\le\lVert t\rVert\), and every `g` in
  `fam.characteristicShellPoints J hK C T₀ (eT.symm t) (eT.symm s)`,
  \[
  \lvert E_x(g)\rvert,\ \lvert\Phi(g)\rvert\le w(g)\,M_b(1+\lVert t\rVert)^p,\qquad
  \lvert E_x(g)-\chi(g)\rvert,\ \lvert\Phi(g)-\chi_\Phi(g)\rvert
    \le w(g)\,M_b e^{-\varepsilon_b\lVert t\rVert};
  \]
- (m) *the minimal shell*: for every `e₀ : (Fin n → ℝ) → ∀ Q, fam.UnitaryPairingExpansion Q`
  with `fam.IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK 1 (E_x) Φ (e₀ x)` for every
  \(x\in\mathbb R^n\), there is \(R_m\) such that for every \(\delta>0\) and every bounded
  \(B_0\subseteq\mathbb R^n\),
  `fam.HasWeakShellRemainderData hK C eT fam.bot T₀ R_m vol u v e₀ δ B₀` holds for the functions
  \(u_x(q)=E_x(\dot q)\) and \(v(q)=\Phi(\dot q)\) on `QG`, evaluated at the chosen
  representatives;
- (a) *vanishing wave-packet pairings*: there is an open dense \(U_0\subseteq\mathbb R^n\) such
  that for every smooth (`ContDiff ℝ ∞`) compactly supported \(\beta:\mathbb R^n\to\mathbb R\)
  with topological support in \(U_0\), the function
  \[
  y\longmapsto\Bigl(\int_{\mathbb R^n}\beta(x)\,E_x(\dot y)\,dx\Bigr)\,\overline{\Phi(\dot y)}
  \]
  on `QG` (Lebesgue measure on \(\mathbb R^n\)) is integrable for `QHaar`, with integral \(0\).

**`HasWeakShellRemainderData.mono`**: weak remainder data with threshold `R` are weak remainder
data with every threshold `R' ≥ R` (a cutoff regular above `R'` is regular above `R`).

**`EisensteinTruncationSourceHypothesesStatement`** says: for every number field `F`, every `G`
and `fam` as above with positive relative rank (`(simpleRelativeRoots fam.i fam.ν).Nonempty`),

1. every subgroup `K` with `hK : IsIwasawaCompact (fam.p fam.bot) K`, compact factors `C`, a base
   point `T₀ : V fam.T` and weights `vol` such that `IsMaximalCompactSubgroup F G K`, the inverse
   image of `K` in every standard Levi \(M_J(\mathbb A)\) is a maximal compact subgroup,
   `IsPositiveTorusCompatible F G fam.T fam.i fam.ν fam.T (𝟙 fam.T) K`, `C.compactSubgroup = K`,
   `IsRationalCovering C`, `IsSiegelCovering … C T₀` and `fam.IsTruncationHaarWeight hK vol`;
2. every standard index `P ≠ fam.top`;
3. every `rho`, `hsmooth`, `hcalc` with `IsClosedSubgroup rho`;
4. every `Φ` with `IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ` (\(\Phi\) is an
   automorphic form for `Kinf` and `rho`, transforms under a unitary character of \(A_G\), and
   \(\Phi\,\sigma_{[G]}^{-m}\) is square integrable for some `m`; the remark before Lemma 7.10,
   journal p. 33) and every `φ` with `IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth
   hcalc (fam.p P) (fam.iU P) (fam.l P) φ` (\(\varphi\in\mathcal A^2_P(G)\));
5. every `hKP : IsIwasawaCompact (fam.p P) K` and every root presentation `r` of `fam.p P` whose
   maximal split torus is a subgroup (`Mono`), whose relative Weyl group is finite (`Fintype`) and
   whose split component maps injectively to that torus (`Mono`), with `hA`, `hT`: the split
   component of `fam.p P` and the torus of `r` are split tori;
6. every `E` and `DE` such that `DE` contains every imaginary parameter, for every \(g\) the
   scalar evaluation \(\lambda\mapsto E(\lambda)(g)\) satisfies `IsMeromorphicInCoordinatesOn`
   with `DE` (in every complex linear chart it is meromorphic on the entire finite-dimensional
   parameter space with domain of holomorphy the preimage of `DE`, an open dense set; in
   particular it is holomorphic at every imaginary parameter), and there is
   \(R\) with \(E(\lambda)\) = `hKP.eisensteinSeries φ λ` for every `r`-regular \(\lambda\) beyond
   \(R\);
7. all coordinates `e`, `ec`, `eT` as above with
   `ec (imaginarySlice x) = imaginaryParameter F (fam.P P) (e x)` for every `x`,

`fam.EisensteinTruncationSourceHypotheses hK C rho hsmooth hcalc T₀ vol P E Φ ec eT` holds.

**`siegelCompactTruncationInductionStep_of_sourceHypotheses`** proves
`SiegelCompactTruncationInductionStepStatement` from `EisensteinWeakBruhatConstantTermStatement`,
`EisensteinImaginaryContinuationStatement`, `ProperEisensteinNormOneOrthogonalityStatement` and
`EisensteinTruncationSourceHypothesesStatement`.

**`EisensteinTemperedTruncationEstimateReductionStatement`** is the implication
\[
\text{(4.3)}\to\text{continuation}\to\text{(4.6)}\to\text{source inputs}\to
\texttt{EisensteinTemperedTruncationEstimateStatement},
\]
that is, `EisensteinWeakBruhatConstantTermStatement → EisensteinImaginaryContinuationStatement →
ProperEisensteinNormOneOrthogonalityStatement → EisensteinTruncationSourceHypothesesStatement →
EisensteinTemperedTruncationEstimateStatement`, and **`eisensteinTemperedTruncationEstimateReduction`**
proves it.

## The proof

`eisensteinTemperedTruncationEstimateReduction` applies
`eisensteinTemperedTruncationEstimate_of_siegelInductionStep` to
`siegelCompactTruncationInductionStep_of_sourceHypotheses`. The inductive step is proved as
follows. Fix the data of `SiegelCompactTruncationInductionStepStatement`: positive relative rank,
the lower estimates `fam.LowerSiegelCompactTruncationEstimates`, `K`, `C`, `T₀`, `vol` with the
premises of item 1, a proper source `P`, `rho`, `Φ`, `φ`, `hKP`, `r`, `E`, `DE` as in items 3–6,
and coordinates `e`, `ec`, `eT`, `eZ` with `ec (ix x) = imaginaryParameter (e x)`, where the
statement's `ix x` is the point \((x_j\,i)_j\), equal to `imaginarySlice x`.

1. *Rank of `rho`.* If \(N=0\), every standard index is `fam.top`
   (`standardIndex_eq_top_of_rank_zero`, using `IsClosedSubgroup rho`), contradicting
   `P ≠ fam.top`; so \(0<N\).
2. *Source inputs.* `EisensteinTruncationSourceHypothesesStatement` gives (e), (g) with a
   threshold \(R_g\), (m), and (a) with an open dense \(U_0\).
3. *Labelled pairing data.* `onAxisEqualLeviInducingPartFromBruhat` (with
   `EisensteinWeakBruhatConstantTermStatement` and `intertwiningSquareIntegrableExpansion`) and
   `onAxisProperTargetBruhatFromEisenstein` (with `EisensteinImaginaryContinuationStatement`,
   `intertwiningSquareIntegrableExpansion` and `ProperEisensteinNormOneOrthogonalityStatement`)
   give `OnAxisEqualLeviEisensteinInducingPartStatement`. With it,
   `eisensteinLabelledPairingData` gives labels `L`, data `e₀ x` for every \(x\), an open dense
   `D` with `imaginarySlice ⁻¹' D` \(=U\), where \(U\) is the set of \(x\) with
   `ec (imaginarySlice x) ∈ fam.genericParameterRegion P L`, the witnesses of
   nonvanishing coroot values on the imaginary slice, the pairing expansion and labelling at every
   \(x\), functions `f T` holomorphic on `D` with `HasImaginaryHyperplanePresentation (f T) D` and
   `f T (imaginarySlice x) = fam.regularizedPairing vol (e₀ x) T`, and the tested decay of `f`
   for tests supported in \(U\).
4. *Central covariance, continuity, integrability.* `eisensteinCentralContinuity` gives
   `a`, `b` with the central covariance, and for every `T` and `z` the continuity of
   \(x\mapsto\) `fam.truncatedPairing hK C T₀ T z (E_x) Φ` and the integrability of the
   truncated pairing integrand on the characteristic region.
5. *Lower estimates.* `hKM J` is the Iwasawa coverage of `KM J` from `intrinsicStandardCompact`.
   For every proper nonempty `J`, `lowerInductionEstimate_cutoff` (with the lower estimates, the
   rational and Siegel coverings and `hKM J`) gives rationally covering compact factors `CM` of
   `low J` for which, with the Haar weights `volM` of `exists_isTruncationHaarWeight`, the
   estimate `(low J).TruncationEstimateAtStatement (hKM J) CM
   (fam.intrinsicLeviTruncationParameter J T₀) volM` holds.
6. *Threshold.* `eisensteinComparableIncrements` (with `intertwiningSquareIntegrableExpansion`,
   hypotheses 1 and 2, \(0<N\), the closed embedding, the maximality premises, the coverings,
   `hKM`, `vol`, the lower estimates of step 5 and the source data) gives \(R_1\). Since the set
   of simple relative roots is finite, the values \(\alpha(T_0)\) are bounded by some \(M\). Put
   \(R_0=\max(R_1,R_m,R_g,1,M)\), where \(R_m\) is the threshold of (m) for the data `e₀` of
   step 3.
7. *Comparable increments.* \(U\) is open (preimage of `D`) and dense
   (`open_dense_genericParameterRegion` with the nonvanishing witnesses). The comparable
   increments of `eisensteinComparableIncrements` at \(R_0\), for `L`, `e₀`, `D`, `f`, hold: its
   hypotheses (a)–(d) on the data come from steps 3 and 4 (at `z = 1`); its (e) is the source
   input (e) at \(x\in U\); its (m) is the source input (m), moved from \(R_m\) to \(R_0\) by
   `HasWeakShellRemainderData.mono`; its (g) is the source input (g), since a cutoff regular above
   \(R_0\) is regular above \(R_g\).
8. *Tested limit.* `RealCharacterDual F (fam.P fam.top)` is finite dimensional (it has the chart
   `eZ`). The characteristic regions cover `QG` (`truncationRegion_covering_of_siegelCovering`).
   `eisensteinImaginaryJointContinuityReduction` with `eisensteinJointRootHyperplane` gives the
   joint continuity of \((x,g)\mapsto E(i\,e(x))(g)\), hence of \((x,g)\mapsto E_x(g)\);
   `eisensteinContinuation_leftRationalInvariant` gives the left invariance of every \(E_x\) under
   \(G(F)\), and \(\Phi\) is continuous and left \(G(F)\)-invariant by hypothesis. The set
   \(U_0\cap U\) is open and dense in \(\mathbb R^n\) (\(U_0\) dense, \(U\) open and dense), and
   \(x\mapsto f(T)(\text{imaginarySlice }x)\) is continuous on \(U\). `testedTruncationLimitOfWavePackets`
   with \(U\) and the dense open \(U_0\cap U\), the comparable increments of step 7, the wave-packet
   vanishing (a) (restricted to tests supported in \(U_0\cap U\subseteq U_0\)) and the decay of `f`
   (tests supported in \(U_0\cap U\subseteq U\)) gives the tested limit on \(U\).
9. *Assembly.* `truncationAnalyticAssembly` with positive rank, the coordinates `ec`, `eT`, `eZ`,
   \(R_0>0\), the labels and their witnesses, `D` open and dense with preimage \(U\), the central
   covariance, the pairing expansion, the continuity and integrability, the holomorphy,
   presentation and values of `f`, the comparable increments and the tested limit gives the
   threshold, the expansions, the holomorphic regularized pairings and the bound, which are the
   conclusion of `fam.TruncationEstimateAtSourceStatement hK C T₀ vol P`; the generic region of the
   conclusion is \(U\), open and dense.

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Scope and relation to the source

The module proves an implication; it does not prove its four hypotheses, and it does not assert
that `E`, `Φ` satisfying the source inputs exist beyond what the Library theorems it applies
give. The source inputs are required at every imaginary parameter \(x\in\mathbb R^n\), for all
bounded parameter sets, and with thresholds chosen after the data; the comparable increments use
them only on the generic region. Their relation to Delorme's argument:

- (e) is the orthogonality of the remainder of a weak constant term to the square-integrable
  inducing forms, sliced along the relative Levi factors. Delorme does not state it separately; in
  the Library it is a hypothesis of the proper shell bounds (`properShellDifferenceBoundsOfEisenstein`,
  module `Langlands.Global.AdelicProperShellEisensteinBounds`), the counterpart of (7.22), (7.23)
  and the induction hypothesis for \(M_Q\) in the proof of Lemma 7.2 (journal pp. 28–29).
- (g) stands for (7.17), (7.18) (journal p. 27) and the polynomial bounds of the tempered
  estimate for \(\Phi\) and of the uniform estimate for Eisenstein series, with the weight
  \(w(g)\) in place of \(e^{\rho(X)}\) and without the central variable \(Z\).
- (m) concerns the minimal parabolic \(Q=P_0\), for which Delorme uses the base case
  \(\dim\mathfrak a_0^{M_0}=0\) of the induction (journal p. 26).
- (a) is the consequence of Lemma 7.4 used in Lemma 7.5: Delorme defines
  \(T_{\Phi,Z}(a)=\int_{[G]^1}E_a(x)^Z\,\overline{\Phi^Z(x)}\,dx\) for the wave packets
  \(E_a=\int_{i\mathfrak a_P^*}a(\lambda)E(\lambda)\,d\lambda\) (by Proposition 5.4, journal p. 20,
  \(E_a\) lies in the Schwartz space of \([G]\)) and proves that its support \(S\) is finite. At
  \(Z=0\), (a) asks only that the wave-packet pairing be absolutely integrable and vanish for all
  real tests supported in some open dense set; if it vanishes for all tests supported off a
  finite set of points \(x\), the complement of that set serves as \(U_0\) when \(n\ge1\).
  Delorme's \(\Phi\) lies in \(\mathcal A^{temp}(G)\); the Lean hypothesis on \(\Phi\) is
  `IsLogSquareIntegrableAutomorphicForm`.

The full source \(P=G\) is not covered by this module; the Library proves the comparison for it
without these inputs (`truncationEstimateAtSource_top_of_haarWeight`, module
`Langlands.Global.AdelicCompactTruncationBaseCases`), and the rank induction of
`Langlands.Global.AdelicSiegelCompactTruncationInduction` combines both.

## Source

P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics **426** (2023),
109107, [doi:10.1016/j.aim.2023.109107](https://doi.org/10.1016/j.aim.2023.109107): Definition 3.7
(journal p. 13); the pairing (3.7) and the exponential polynomials \(p_P\) (journal p. 15); (4.3)
(journal pp. 16–17); (4.6) (journal pp. 17–18); Proposition 5.4 (journal p. 20); (7.1) (journal
p. 22); \(T_{0,M_Q}\) (journal p. 23); (7.8)–(7.12), Theorem 7.1 and the base case of the induction
(journal pp. 24–26); Lemma 7.2 (journal p. 26) and its proof with (7.17), (7.18) (journal pp. 26–30);
(7.27), \(T_{\Phi,Z}\) and Lemma 7.4 (journal pp. 31–32); Lemmas 7.5–7.7 and the end of the proof
of Theorem 7.1 (journal p. 32); the remark before Lemma 7.10 (journal p. 33). The published PDF is
`delorme-2023-spectral-theorem-langlands`, SHA-256
`9b2e82af72ac45c9745357d475153d43d29ec3e1ea68bf51980acf466110e2df`. The decomposition of the
proof into the Library statements named above is derived content of the Library.
