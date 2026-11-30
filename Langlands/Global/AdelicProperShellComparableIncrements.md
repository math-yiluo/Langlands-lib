# Comparable increments from bounds on the proper shell differences

Delorme proves the comparable-increment estimate of Lemma 7.2 by cutting the upper
characteristic region into shells indexed by the standard parabolics \(Q\) and by bounding,
for each proper \(Q\), the integral over the shell minus the matching part of the regularized
pairing. This module isolates the last step of that argument. It defines what it means for the
proper shell differences to satisfy bounds of Delorme's type (7.21)
(`HasProperShellDifferenceBounds`). It states and proves that such bounds give the
comparable-increment estimate in the form of the increment hypothesis of
`TruncationAnalyticAssemblyStatement` (`ProperShellComparableIncrementsStatement`, proved by
`comparableIncrements_of_properShellBounds`). The module does not prove the shell bounds for
Eisenstein series. They are a hypothesis of the statement.

## Data and notation

`F` is a number field, `G` an affine group scheme over `Spec F`, locally of finite type, with
affine structure morphism, and `fam` a standard parabolic family of `G`. Its fields give the
connected reductivity of `G`, the maximal split torus `fam.T`, the generic cocharacter, the
relative coroots, and the standard parabolics indexed by the standard indices `Idx` (sets of
simple relative roots); `fam.top` is the index of `G` itself. `V fam.T` is the real vector space
of cocharacters of the torus.

- `K` is a subgroup of \(G(\mathbb A)\) with `hK : IsIwasawaCompact (fam.p fam.bot) K`, the
  Iwasawa coverage \(P_0(\mathbb A)K = G(\mathbb A)\) for the minimal standard parabolic.
- `C` is a choice of compact factors (compact sets \(\Omega_N\subseteq N_0(\mathbb A)\),
  \(\Omega_M\subseteq M_0(\mathbb A)^1\) and a compact subgroup of \(G(\mathbb A)\)). The
  statement assumes that its compact subgroup is `K` (`C.compactSubgroup = K`) and that it
  satisfies Delorme's rational coverings (7.1), \(N_0(\mathbb A) = N_0(F)\Omega_N\) and
  \(M_0(\mathbb A)^1 = M_0(F)\Omega_M\) (`IsRationalCovering C`).
- `T₀ : V fam.T` is the lower cutoff of the characteristic regions.
- `QG` is the norm-one rational quotient \(G(F)\backslash G(\mathbb A)^1\) and `dG` its Haar
  measure `normOneRationalQuotientHaarMeasure F G`. `fam.truncationRegion hK C T₀ T` is the
  characteristic region \(\mathcal C^G_T\) of the cutoff `T` in `QG`.
- `fam.IsRegularTruncationParameter R₀ T` says that `T` lies in the real span of the relative
  coroots and \(\alpha(T)\ge R_0\) for every simple relative root \(\alpha\).
- `eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)` is a choice of real coordinates, used for the norm
  \(\lVert t\rVert\) of a cutoff `T = eT.symm t`. `fam.truncationSector eT δ` is the set of
  coordinate vectors `t` with `eT.symm t` in the coroot span and
  \(\alpha(\mathrm{eT}^{-1}t)\ge\delta\lVert t\rVert\) for all simple relative roots.
- The parameters are points `x : Fin n → ℝ`. For each `x` there is an integrand `f x : QG → ℂ`
  and, for every standard index `I`, unitary exponential-polynomial data
  `data x I : fam.UnitaryPairingExpansion I` on \(\mathfrak a_I^G\). `(data x I).IsRegular`
  says that no listed exponent has a vanishing coroot value. `vol : Idx → ℝ` are the weights and
  `fam.regularizedPairing vol (data x) T` is the regularized pairing
  \(\sum_I \operatorname{vol}(I)\) times the regularized cone integral of `data x I` at `T`
  (Delorme's \(\omega^T_{P_0}\), (7.8)–(7.12)).
- For a standard index `Q` and cutoffs `T`, `S`,
  `fam.presentedCharacteristicShellIntegral hK C Q T₀ T S (f x)` is the integral of `f x` over
  the shell of `Q` between the cutoffs `T` and `T + S`, computed on the presented rational
  parabolic quotient of `Q` with the ambient Haar measure (module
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

## The shell bounds

`HasProperShellDifferenceBounds hK C eT T₀ R₀ vol f data U` holds when for every \(\delta>0\)
and every bounded set \(B_0\subseteq U\) there are \(B\ge 0\) and \(\varepsilon>0\) such that
\[
\Bigl\lVert \int_{\text{shell of }Q} f_x \;-\; \sum_{I\le Q}\operatorname{vol}(I)\,
  A^{x}_{I,Q}(T,S) \Bigr\rVert \le B\,e^{-\varepsilon\lVert t\rVert}
\]
for every proper standard index \(Q\ne G\), every \(x\in B_0\), and all `t`, `s` in the sector
of margin \(\delta\) with `T = eT.symm t` regular above \(R_0\), `S = eT.symm s` and
\(\lVert s\rVert\le\lVert t\rVert\). Here the first term is
`presentedCharacteristicShellIntegral` and \(A^x_{I,Q}(T,S)\) is
`(data x I).relativeFaceIntegral`, the sum being the finite sum over the indices \(I\le Q\).

The definition applies to arbitrary integrands, data and weights. In Delorme's argument the
integrand is the truncated pairing of an Eisenstein series with a test function, the data are
the polynomial exponential parts of their weak constant terms and the weights are the volumes of
(7.9). Then the first term is \(I_Q(T,\lambda)\) of (7.20) (at \(Z = 0\)) and the subtracted sum
corresponds to \(J_Q(T,\lambda)\), written on journal p. 29 as a sum over the standard
parabolics \(P_1\subseteq Q\). Delorme bounds \(I_Q - I_Q^w\) by (7.22) and \(I_Q^w - J_Q\) by
the induction hypothesis applied to \(M_Q\), each by a function of type (7.21).

## The statement

`ProperShellComparableIncrementsStatement fam` says: for every `K` with `hK`, every `C` with
`C.compactSubgroup = K` and `IsRationalCovering C`, and every `T₀`, there is \(R>0\) such that for
every \(R_0\ge R\), all coordinates `eT`, weights `vol`, integrands `f`, data `data`, sets
`U`, functions `ω : V fam.T → (Fin n → ℂ) → ℂ` and maps `ix : (Fin n → ℝ) → (Fin n → ℂ)` the
following holds. Assume

1. `(data x I).IsRegular` for all `x ∈ U` and all `I`;
2. `f x` is integrable on `fam.truncationRegion hK C T₀ T` with respect to `dG`, for every `x`
   and every `T` regular above \(R_0\);
3. `ω T (ix x) = fam.regularizedPairing vol (data x) T` for every `x ∈ U` and every `T` regular
   above \(R_0\);
4. `HasProperShellDifferenceBounds hK C eT T₀ R₀ vol f data U`.

Then for every \(\delta>0\) and every bounded \(B_0\subseteq U\) there are \(B\ge 0\) and
\(\varepsilon>0\) such that, writing
\(\Delta_x(T) = \int_{\mathcal C^G_T} f_x\,d\mathrm{G} - \omega(T, \mathrm{ix}(x))\),
\[
\operatorname{dist}\bigl(\Delta_x(\mathrm{eT}^{-1}t),\ \Delta_x(\mathrm{eT}^{-1}(t+s))\bigr)
  \le B\,e^{-\varepsilon\lVert t\rVert}
\]
for every \(x\in B_0\) and all `t`, `s` in the sector of margin \(\delta\) with
`eT.symm t` regular above \(R_0\) and \(\lVert s\rVert\le\lVert t\rVert\).

This is the shape of the increment hypothesis of `TruncationAnalyticAssemblyStatement`, where
`f x` is the truncated pairing integrand, `ix` the imaginary slice and `ω` the extended
regularized pairing. Compared with Delorme's Lemma 7.2 (journal p. 26), the displacement is
bounded by \(\lVert s\rVert\le\lVert t\rVert\) (his \(k_0 = 1\)), norms are taken in the
coordinates `eT`, and there is no central variable \(Z\): the statement concerns one function
of `x` at a time, and the central translates are handled in `TruncationAnalyticAssemblyStatement`.
The threshold \(R\) depends only on `fam`, `K`, `C` and `T₀`.

## Proof

The threshold \(R\) is the one of `characteristicRegularizedIncrement`. Given the data, take the
constants \(B,\varepsilon\) of the shell bounds for \(\delta\) and \(B_0\). The sector condition
gives \(\alpha(S)\ge\delta\lVert s\rVert\ge 0\) for the simple roots, so \(T+S\) is again
regular above \(R_0\), and \(\alpha(T)\ge R_0\ge R\). Then `characteristicRegularizedIncrement`,
applied to `f x` (integrable on the region of \(T+S\) by assumption 2) and the regular data
`data x`, writes \(\Delta_x(T+S)-\Delta_x(T)\) (after replacing `ω` by the regularized pairing at
\(T\) and \(T+S\) through assumption 3) as the finite sum over the proper standard indices of
the shell differences. The triangle inequality and the shell bounds bound it by the number of
proper standard indices times \(B e^{-\varepsilon\lVert t\rVert}\), which is the constant of the
conclusion.

P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107,
§7: Lemma 7.2, journal p. 26; the shells (7.13), p. 26; (7.20), p. 27; (7.21) and (7.22),
p. 28; \(J_Q(T,\lambda)\), p. 29; (7.25), p. 30.
[Published article](https://doi.org/10.1016/j.aim.2023.109107)
