# Automorphy of continued relative Eisenstein series, from the slice criterion

The module `Langlands.Global.AdelicRelativeEisensteinHolomorphyAutomorphyReduction` derives
`RelativeEisensteinHolomorphyAutomorphyStatement` (module
`Langlands.Global.AdelicRelativeEisensteinHolomorphyAutomorphyStatement`; Bernstein–Lapid 2024,
Theorem 2.3 (1), applied to the Levi \(M_J\)) from one premise,
`ParabolicSliceAutomorphyCriterionStatement` (module
`Langlands.Global.AdelicParabolicSliceAutomorphyStatement`; the "if" direction of
Mœglin–Waldspurger I.2.17). It states the implication as
`RelativeEisensteinHolomorphyAutomorphyReductionStatement` and proves it as
`relativeEisensteinHolomorphyAutomorphyReduction`. It does not prove the premise.

## The statement

`RelativeEisensteinHolomorphyAutomorphyReductionStatement` is the proposition
\[
  \texttt{ParabolicSliceAutomorphyCriterionStatement}\to
  \texttt{RelativeEisensteinHolomorphyAutomorphyStatement}.
\]
Both propositions are those of the Library modules named above, unchanged.

## The proof

Fix the data of `RelativeEisensteinHolomorphyAutomorphyStatement`: \(F\), \(G\), `fam`, indices
\(L\le J\), `t : NestedLeviParabolic fam L J`, \(K\) with the Iwasawa property for \(P_L\)
(`hKL`) and for the minimal standard parabolic, the maximality hypotheses on \(K\), `rho`,
`hsmooth`, an automorphic form \(\psi\) on \(U_L(\mathbb A)M_L(F)\backslash G(\mathbb A)\), the
function \(E\) and the set \(D\) with hypotheses 1 and 2 (for a real number \(R_0\)), and
\(\mu_0\in D\). Write \(\psi_\mu\) for `hKL.parameterTwist ψ μ`, \(\mu'\) for
`fam.intrinsicNestedParameterEquiv hLJ μ`, and "\(R\)-regular" for the regularity condition of
hypothesis 2 at \(\mu'\).

**The case \(N=0\).** Then \(G(\mathbb A)\) has at most one point
(`subsingleton_adelicGroupPoints_of_rank_zero`), and every function on it is automorphic
(`isAutomorphicFunctionOn_of_subsingleton`, with the growth bound \(\|E(\mu_0)(1)\|+1\)).

From now on \(N>0\).

1. *Compact subgroups and the intrinsic presentation.* The index `fam.indexOfSimpleRoots ∅` is
   `fam.bot`, so \(K\) has the Iwasawa property for \(P_J\) (`isIwasawaCompact_of_bot`). Its
   inverse image \(K_M\) in \(M_J(\mathbb A)\) is maximal compact by hypothesis. Let \(t'\) be
   `t.intrinsicPresentation hLJ`, which presents \(P_L\cap M_J\) as a standard parabolic of the
   intrinsic standard family `fam.intrinsicStandardFamily J`. \(K_M\) has the Iwasawa property
   for it (`intrinsicPresentation_isIwasawaCompact`). The composite of `t'.inclusion` with
   `fam.p J` is `fam.p L`, so the twists of \(\psi\) built from either agree. The restriction
   of parameters along `t'.ambientParabolicHom` is `fam.intrinsicNestedParameterEquiv hLJ`, and
   \(\psi\) is left invariant under the rational points of \(P_L\).
2. *The regular region.* For every \(R\) and every linear chart of the parameter space of
   \(P_L\cap M_J\), the set of \(R\)-regular parameters is open and nonempty in the chart
   (`ParabolicRootPresentation.isOpen_regularParameter_inCoordinates` and
   `nonempty_regularParameter_inCoordinates`, module
   `Langlands.Global.AdelicEisensteinRegularRegion`). By hypothesis 1, \(D\) is open and dense
   in every chart.
3. *The identity principle used throughout* (private lemma `eq_of_eq_of_mem_chartOpen`). Two
   functions that are meromorphic in linear coordinates and agree at every \(\mu\) whose image
   \(\mu'\) lies in a set open and nonempty in every chart agree at every point where both are
   holomorphic. This is `IsMeromorphicInCoordinatesOn.eqOn_of_eqOn_open` (module
   `Langlands.Analysis.Meromorphic.ScalarIdentity`) in one chart.
4. *Slices of \(\psi\).* For every \(\kappa\in K\), the normalized slice
   \(\psi^\kappa(m)=\delta_{P_J}(m)^{-1/2}\psi(m\kappa)\) is automorphic on the quotient of
   \(M_J(\mathbb A)\) by the unipotent radical and Levi rational points of \(P_L\cap M_J\)
   (`NestedLeviParabolic.normalizedNestedLeviAutomorphy`, module
   `Langlands.Global.AdelicNormalizedNestedLeviAutomorphy`). By Godement's criterion on \(M_J\)
   (`EisensteinAbsoluteConvergenceStatement.exists_summable_eisensteinTerm`, applied to the
   Library theorem `eisensteinAbsoluteConvergence`), there is \(R_\kappa\) such that the
   Eisenstein series of \(M_J\) of \(\psi^\kappa\), for \(K_M\), is absolutely summable at every
   \(R_\kappa\)-regular parameter.
5. *Left invariance of \(E(\mu_0)\) under \(U_J(\mathbb A)\).* Let \(\mu\) be \(R_0\)-regular, so
   that \(E(\mu)\) is the relative series \(\sum_\gamma\psi_\mu(\gamma g)\). For
   \(\gamma\in P_J(F)\) and \(u\in U_J(\mathbb A)\) one has \(\gamma u=v\gamma\) with
   \(v\in U_J(\mathbb A)\subseteq U_L(\mathbb A)\), since \(U_J\) is normal in \(P_J\); and
   \(\psi_\mu\) is left \(U_L(\mathbb A)\)-invariant (`isLeftInvariantUnder_parameterTwist`).
   So each term is unchanged when \(g\) is replaced by \(ug\) (private lemma
   `parameterTwist_rational_radical_mul`), and so is the sum. Step 3 extends the equality
   \(E(\mu)(ug)=E(\mu)(g)\) to \(\mu_0\).
6. *Right \(K\)-translates.* The right \(K\)-translates of \(\psi\) span a finite-dimensional
   space (`finiteDimensional_compactRightTranslateSpan_of_adelicSmooth`). Choosing a basis
   \(\psi(\cdot\,k_i)\) of translates gives coefficients \(c_i(k)\), continuous in \(k\), with
   \(\psi(gk)=\sum_ic_i(k)\psi(gk_i)\); they depend only on the function \(\psi(\cdot\,k)\)
   (private lemma `exists_compactTranslateBasis`). We show
   \(E(\mu_0)(gk)=\sum_ic_i(k)E(\mu_0)(gk_i)\). The right side is meromorphic in coordinates
   with domain \(D\) (`IsMeromorphicInCoordinatesOn.sum`). Write \(g=umk''\) with
   \(u\in U_J(\mathbb A)\), \(m\in M_J(\mathbb A)\), \(k''\in K\), and let \(\mu\) be
   \(R\)-regular for \(R\ge R_0\) and \(R\ge R_{k''k_i}\) for all \(i\). The height \(H_{P_L}\)
   is right \(K\)-invariant (`IsIwasawaCompact.heightPower_mul_right`), so
   \(\psi_\mu(xk)=\sum_ic_i(k)\psi_\mu(xk_i)\) (private lemma `parameterTwist_mul_compact`). Each
   relative series \(\sum_\gamma\psi_\mu(\gamma gk_i)\) is summable: by the termwise invariance of
   step 5 its terms are those at \(mk''k_i\), and the comparison with \(M_J\)
   (`NestedLeviParabolic.relativeEisensteinLeviComparison`, second part, module
   `Langlands.Global.AdelicRelativeEisensteinLevi`) transfers the summability of step 4. So the
   sum over \(\gamma\) of the finite sums is the finite sum of the series, and the identity holds
   at \(\mu\). Step 3 extends it to \(\mu_0\).
7. *Slices of \(E(\mu_0)\).* Fix \(k\in K\). The function
   \(\nu\mapsto\bigl(m\mapsto\delta_{P_J}(m)^{-1/2}E(\mu)(mk)\bigr)\), \(\nu=\mu'\), is
   meromorphic in coordinates with domain the image of \(D\). At \(R_0\)-regular \(\nu\) it is the
   Eisenstein series of \(M_J\) of \(\psi^k\) at \(\nu\), for \(K_M\)
   (`relativeEisensteinLeviComparison`, first part). The Library theorem
   `eisensteinHolomorphyAutomorphy` (module `Langlands.Global.AdelicEisensteinHolomorphicGrowthLift`)
   for \(M_J\) and \(P_L\cap M_J\), with the continuation `eisensteinMeromorphicContinuation`
   (module `Langlands.Global.AdelicEisensteinContinuationProof`), shows that its value at
   \(\mu_0'\) is automorphic on \(M_J(F)\backslash M_J(\mathbb A)\). This value is the slice of
   \(E(\mu_0)\) at \(k\).
8. *Left invariance under \(U_J(\mathbb A)M_J(F)\)* (private lemma
   `isLeftInvariantUnder_parabolicQuotient_of_slices`). Write \(g=umk\). For \(y\in M_J(F)\),
   \(yu=vy\) with \(v\in U_J(\mathbb A)\), and \(\delta_{P_J}(y)=1\) (`characterLog_rational`).
   So \(E(\mu_0)(yg)=E(\mu_0)(ymk)\), which equals \(E(\mu_0)(mk)\) by the
   \(M_J(F)\)-invariance of the slice at \(k\) (step 7) and step 5.
9. *Continuity* (private lemma `continuous_of_slices`). The map
   \(P_J(\mathbb A)\times K\to G(\mathbb A)\), \((q,k)\mapsto qk\), is continuous, surjective and
   closed (`IsIwasawaCompact.isClosedMap_mul`), hence a quotient map. Its composite with
   \(E(\mu_0)\) is \((q,k)\mapsto\sum_ic_i(k)E(\mu_0)(qk_i)\) by step 6. By step 5,
   \(E(\mu_0)(qk_i)=\delta_{P_J}(\bar q)^{1/2}\) times the slice at \(k_i\) evaluated at the Levi
   projection \(\bar q\) of \(q\), which is continuous in \(q\) by step 7.
10. *Finite level.* \(\psi\) is right invariant under an open subgroup \(L_\psi\) of
   \(G(\mathbb A_f)\). Intersect it with the image of \(K\) in \(G(\mathbb A_f)\), which is open
   (`IsMaximalCompactSubgroup.isOpen_finite`). For \(l\) in the intersection, the translate
   \(\psi(\cdot\,l)\) is \(\psi\), so \(c_i(l)=c_i(1)\), and step 6 gives
   \(E(\mu_0)(gl)=E(\mu_0)(g)\).
11. *\(K_\infty\)-finiteness.* By step 6, every right \(K_\infty\)-translate of \(E(\mu_0)\) lies
   in the span of the finitely many functions \(E(\mu_0)(\cdot\,k_i)\).
12. Steps 7–11 are the hypotheses of `ParabolicSliceAutomorphyCriterionStatement` for \(P_J\)
   and \(f=E(\mu_0)\). Its conclusion is the automorphy of \(E(\mu_0)\) on
   \(U_J(\mathbb A)M_J(F)\backslash G(\mathbb A)\).

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, Journal of
  the American Mathematical Society 37 (2024), 187–234. Theorem 2.3 (1) (p. 191), here for the
  Levi \(M_J\), enters through `eisensteinHolomorphyAutomorphy`.
  [Bernstein–Lapid](https://doi.org/10.1090/jams/1020)
- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*, Cambridge
  University Press (1995). I.2.17 (pp. 37–38): the slice criterion, the premise of the
  implication. II.1.5 (pp. 85–87): Godement's convergence criterion, used in step 4 through
  `eisensteinAbsoluteConvergence`.
  [Mœglin–Waldspurger](https://doi.org/10.1017/CBO9780511470905)
