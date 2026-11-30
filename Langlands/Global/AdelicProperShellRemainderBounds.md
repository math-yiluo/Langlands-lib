# Proper shell differences from weak remainder bounds

In the proof of Lemma 7.2, Delorme bounds each proper shell difference in two steps. On the
shell of a proper standard parabolic \(Q\) he replaces the Eisenstein series and the test
function by their weak constant terms along \(Q\). The estimates (7.17) and (7.18) and the
tempered bounds make the cost of this replacement exponentially small (his (7.22)). He then
compares the integral of the product of the weak constant terms with the matching part of the
regularized pairing. This module isolates the first step. It defines the data of one shell
(`HasWeakShellRemainderData`): pointwise bounds of the type (7.17), (7.18) and a bound for the
second step. It states and proves that these data, for every proper shell, give the shell bounds
`HasProperShellDifferenceBounds` of the module
`Langlands.Global.AdelicProperShellComparableIncrements`
(`ProperShellRemainderBoundsStatement`, proved by `properShellRemainderBounds`). The module does
not prove the weak shell data for Eisenstein series. They are a hypothesis of the statement.

## Data and notation

`F` is a number field, `G` an affine group scheme over `Spec F`, locally of finite type, with
affine structure morphism, and `fam` a standard parabolic family of `G`. Its fields give the
connected reductivity of `G`, the maximal split torus `fam.T`, the generic cocharacter, the
relative coroots, and the standard parabolics indexed by the standard indices `Idx` (sets of
simple relative roots); `fam.top` is the index of `G` itself. `V fam.T` is the real vector space
of cocharacters of the torus.

- `K` is a subgroup of \(G(\mathbb A)\) with `hK : IsIwasawaCompact (fam.p fam.bot) K`. This
  hypothesis has two fields: `K` is compact, and \(P_0(\mathbb A)K = G(\mathbb A)\) for the
  minimal standard parabolic \(P_0\) (Iwasawa coverage with the parabolic factor on the left).
  Compactness of the subgroup stored in `C` (next item) is a separate field of `C`.
- `C` is a choice of compact factors (compact sets \(\Omega_N\subseteq N_0(\mathbb A)\),
  \(\Omega_M\subseteq M_0(\mathbb A)^1\) and a compact subgroup of \(G(\mathbb A)\)). The
  statement assumes Delorme's rational coverings (7.1), \(N_0(\mathbb A) = N_0(F)\Omega_N\) and
  \(M_0(\mathbb A)^1 = M_0(F)\Omega_M\) (`IsRationalCovering C`). It does not assume that the
  compact subgroup of `C` is `K`.
- `T₀ : V fam.T` is the lower cutoff of the characteristic regions, and `R₀` a real threshold.
  `fam.IsRegularTruncationParameter R₀ T` says that `T` lies in the real span of the relative
  coroots and \(\alpha(T)\ge R_0\) for every simple relative root \(\alpha\).
- `eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)` is a choice of real coordinates, used for the norm
  \(\lVert t\rVert\) of a cutoff `T = eT.symm t`. `fam.truncationSector eT δ` is the set of
  coordinate vectors `t` with `eT.symm t` in the coroot span and
  \(\alpha(\mathrm{eT}^{-1}t)\ge\delta\lVert t\rVert\) for all simple relative roots.
- `QG` is the norm-one rational quotient \(G(F)\backslash G(\mathbb A)^1\). For a standard index
  `Q`, `Y[Q]` is the quotient \(P_Q(F)\backslash G(\mathbb A)^1\) of the norm-one adelic group
  by the rational points of the parabolic `fam.p Q` (`parabolicRationalNormOneSubgroup`), with
  the quotient Haar measure `dP[Q]` (`LeftCosetSpace.haarQuotientMeasure`).
- The parameters are points `x : Fin n → ℝ`. `u : (Fin n → ℝ) → QG → ℂ` and `v : QG → ℂ` are
  functions on `QG`; for every standard index `I`, `data x I : fam.UnitaryPairingExpansion I` is
  unitary exponential-polynomial data on \(\mathfrak a_I^G\), and `vol : Idx → ℝ` are weights.
- For a standard index `Q` and cutoffs `T`, `S`, `fam.characteristicShellPoints Q hK C T₀ T S`
  is the set of points of \(G(\mathbb A)^1\) built from the compact factors whose height lies in
  the shell of `Q` between the cutoffs `T` and `T + S`, and
  `fam.presentedCharacteristicShellLift Q hK C T₀ T S` is its image in `Y[Q]` (module
  `Langlands.Global.AdelicCharacteristicShellMeasure`).
  `fam.presentedCharacteristicShellIntegral hK C Q T₀ T S f` is the integral of `f` over this
  shell, computed on `Y[Q]` with the ambient Haar measure (module
  `Langlands.Global.AdelicCharacteristicRegularizedIncrement`). For `I ≤ Q`,
  `(data x I).relativeFaceIntegral hIQ T S` (module
  `Langlands.Global.AdelicRegularizedPairingIncrement`) is a sum over the exponents of
  `data x I` of integrals over the strict split shell of `Q` between the cutoffs `T` and
  `T + S`, written in the coordinates of the simple roots outside `Q` with Lebesgue measure.
  The integrand at a split point is the regularized integral (module
  `Langlands.Global.AdelicRegularizedFaceIntegral`) of the exponential polynomial of
  `data x I` along the translated negative face spanned by the coordinates of the simple roots
  in `Q` outside `I`; the vertex of the face has the weight coordinates of \(\pi_I T + H -
  \pi_Q T\), where \(H\) is the split vector of the point and \(\pi_I\), \(\pi_Q\) are the
  projections onto \(\mathfrak a_{P_I}\) and \(\mathfrak a_{P_Q}\) along the coroots of `I` and `Q`
  (`levelProjection`). In Delorme's expression of
  \(J_Q(T,\lambda)\) as a sum over \(P_1\subseteq Q\) (journal p. 29) this is the term of
  \(P_1=P_I\), whose domain is the split region \(\mathfrak a_Q^{G,++}(T+S,T)\) plus the
  translated negative Levi cone \(\mathfrak a^{M_Q}_{P_1\cap M_Q,-}(T)\). For `I = Q` the face
  has no directions, and only the integration over the split shell remains.
- `fam.minimalShellHalfModulus hK g` is the half-modulus \(\delta_{P_0}^{1/2}\) evaluated at the
  Iwasawa height \(H_0(g)\) of `g` for the minimal standard parabolic and the compact `K` (module
  `Langlands.Global.AdelicCharacteristicShellErrorIntegral`); its norm is
  \(w(g) = e^{\rho(H_0(g))}\). The height is computed from the actual decomposition
  \(g = pk\) with \(p\in P_0(\mathbb A)\), \(k\in K\), so it is invariant under left
  multiplication by \(N_0(\mathbb A)\) and adds the logarithm of a left factor in
  \(P_0(\mathbb A)\) (module `Langlands.Global.AdelicIwasawaHeight`). At a point
  \(g = n_Q\exp(X)\omega\) as in (7.17), with \(\omega\) in a compact set, this gives
  \(w(g) = e^{\rho(X)}\,e^{\rho(H_0(\omega))}\). It equals Delorme's factor \(e^{\rho(X)}\) when
  \(\rho(H_0(\omega)) = 0\), for instance when \(\omega\in K\). In general the correction
  \(e^{\rho(H_0(\omega))}\) is positive. The height is continuous on \(G(\mathbb A)\), so on
  Delorme's compact set of \(\omega\) the correction is bounded above and below by positive
  constants. Bounds with the weight \(w(g)\) and bounds with Delorme's weight \(e^{\rho(X)}\)
  therefore differ only by a change of the constants in (7.17) and (7.18). This comparison
  explains the hypothesis; the Lean statement uses only the weight \(w(g)\) and does not use
  continuity of the height.

## The weak shell data

`HasWeakShellRemainderData hK C eT Q T₀ R₀ vol u v data δ B₀` holds when there are functions
`u₀ : (Fin n → ℝ) → Y[Q] → ℂ` and `v₀ : Y[Q] → ℂ`, all measurable, and constants \(M>0\),
\(\varepsilon>0\), \(p\in\mathbb N\), \(B\ge 0\), \(\varepsilon'>0\) with the following property.
For every \(x\in B_0\) and all `t`, `s` in `fam.truncationSector eT δ` with `T = eT.symm t`
regular above \(R_0\), `S = eT.symm s` and \(\lVert s\rVert\le\lVert t\rVert\):

1. at every point \(g\) of `fam.characteristicShellPoints Q hK C T₀ T S`, with
   \(w(g) = \lVert\)`fam.minimalShellHalfModulus hK g`\(\rVert\), writing \([g]\) for the class of
   \(g\) in `QG` and \([g]_Q\) for its class in `Y[Q]`,
   \[
   \lvert u_x[g]\rvert,\ \lvert v[g]\rvert \le w(g)\,M(1+\lVert t\rVert)^p,\qquad
   \lvert u_x[g]-u_{0,x}[g]_Q\rvert,\ \lvert v[g]-v_0[g]_Q\rvert
     \le w(g)\,M e^{-\varepsilon\lVert t\rVert};
   \]
2. the weak shell integral differs from the matching face integrals by
   \[
   \Bigl\lVert \int_{\text{shell of }Q} u_{0,x}\,\overline{v_0}\,d\mathrm P_Q
     \;-\; \sum_{I\le Q}\operatorname{vol}(I)\,A^{x}_{I,Q}(T,S) \Bigr\rVert
   \le B\,e^{-\varepsilon'\lVert t\rVert},
   \]
   where the integral is over `fam.presentedCharacteristicShellLift Q hK C T₀ T S` with respect
   to `dP[Q]`, \(A^x_{I,Q}(T,S)\) is `(data x I).relativeFaceIntegral`, and the sum is the finite
   sum over the indices \(I\le Q\).

The definition applies to arbitrary functions, data and weights. In Delorme's argument `u x` is
the Eisenstein series at the parameter `x` and `v` the test function \(\Phi\), both at \(Z = 0\),
`u₀ x` and `v₀` are their weak constant terms \(E_Q^w\) and \(\Phi_Q^w\) along \(Q\), which are
left invariant under \(P_Q(F)\) and so are functions on `Y[Q]`. Item 1 is then the content of
(7.17) and (7.18) on the shell (journal p. 27), with the weight \(w(g)\) in place of
\(e^{\rho(X)}\) as explained above, together with the polynomial bounds coming from
the tempered estimate for \(\Phi\) and the uniform estimate for Eisenstein series. Item 2 is the
bound for \(I_Q^w(T,\lambda) - J_Q(T,\lambda)\) that Delorme derives from the induction hypothesis
for \(M_Q\) (journal pp. 28–29).

## The statement

`ProperShellRemainderBoundsStatement fam` says: for every `K` with `hK`, every `C` with
`IsRationalCovering C`, every `T₀`, all coordinates `eT`, thresholds `R₀`, weights `vol`,
functions `u`, `v`, data `data` and sets `U`, assume

1. `u x` is measurable for every `x`, and `v` is measurable;
2. `HasWeakShellRemainderData hK C eT Q T₀ R₀ vol u v data δ B₀` for every \(\delta>0\), every
   bounded set \(B_0\subseteq U\) and every proper standard index \(Q\ne\) `fam.top`.

Then `HasProperShellDifferenceBounds hK C eT T₀ R₀ vol (fun x q => u x q * star (v q)) data U`:
for every \(\delta>0\) and every bounded \(B_0\subseteq U\) there are \(B\ge 0\) and
\(\varepsilon>0\) such that
\[
\Bigl\lVert \int_{\text{shell of }Q} u_x\,\overline{v} \;-\; \sum_{I\le Q}\operatorname{vol}(I)\,
  A^{x}_{I,Q}(T,S) \Bigr\rVert \le B\,e^{-\varepsilon\lVert t\rVert}
\]
for every proper standard index \(Q\), every \(x\in B_0\), and all `t`, `s` in the sector of
margin \(\delta\) with `T = eT.symm t` regular above \(R_0\), `S = eT.symm s` and
\(\lVert s\rVert\le\lVert t\rVert\). Here the integral is
`presentedCharacteristicShellIntegral`. These are bounds of Delorme's type (7.21) at \(Z = 0\),
and `ProperShellComparableIncrementsStatement` turns them into the comparable-increment estimate
of Lemma 7.2. Compared with Delorme, the displacement is bounded by
\(\lVert s\rVert\le\lVert t\rVert\) (his \(k_0 = 1\)), norms are taken in the coordinates `eT`,
and there is no central variable \(Z\).

## Proof

Fix \(\delta>0\) and a bounded \(B_0\subseteq U\). For each proper standard index \(Q\) take the
weak shell data. Pull `u x` and `v` back to `Y[Q]` along the projection
`LeftCosetSpace.projectionOfLE` from `Y[Q]` onto `QG` (measurable by
`LeftCosetSpace.measurable_projectionOfLE`). Apply `characteristicShellRemainder` (module
`Langlands.Global.AdelicCharacteristicShellRemainder`) to these pullbacks and to `u₀`, `v₀`,
with \(k_0 = 1\) and the constants \(M\), \(\varepsilon\), \(p\) of the data. It gives
\(B_1>0\) and a rate \(d>0\), independent of `x`, `T` and `S`. By item 1 of the data its
pointwise hypotheses hold at every \(x\in B_0\) and every admissible pair of cutoffs. So the
integral of \(u_x\overline v\) over the shell, which is `presentedCharacteristicShellIntegral`
by definition, differs from the integral of \(u_{0,x}\overline{v_0}\) by at most
\(B_1e^{-d\lVert t\rVert}\). The triangle inequality with item 2 bounds the shell difference by
\((B_1+B)e^{-\min(d,\varepsilon')\lVert t\rVert}\).

There are finitely many standard indices (subsets of the finite set of simple relative roots).
The conclusion takes as constant the sum of these constants over the proper standard indices,
and as rate the least of their rates and \(1\).

P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107,
§7: Lemma 7.2, journal p. 26; (7.17), (7.18) and (7.20), p. 27; (7.21) and (7.22), p. 28;
\(J_Q(T,\lambda)\), p. 29.
[Published article](https://doi.org/10.1016/j.aim.2023.109107)
