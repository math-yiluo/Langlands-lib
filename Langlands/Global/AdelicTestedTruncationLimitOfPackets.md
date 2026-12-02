# Tested truncation limits from vanishing wave-packet pairings

The Library statement `TruncationAnalyticAssemblyStatement` (module
`Langlands.Global.AdelicTruncationAnalyticAssembly`) assembles the comparison of the
characteristic and regularized pairings of Theorem 7.1 of P. Delorme, *On the spectral theorem of
Langlands*, Advances in Mathematics **426** (2023), 109107 (journal pp. 25–26). One of its
hypotheses is a *tested limit*: for every smooth compactly supported test \(\beta\) supported in
the generic region \(U\), the integral of \(\beta\) against the discrepancy between the two
pairings tends to zero as the truncation parameter tends to infinity in a sector. This module
derives that hypothesis from the inputs of Delorme's Lemmas 7.4–7.6 (journal pp. 31–32), in the
order of Delorme's argument:

- Lemma 7.4 shows that the distribution \(T_{\Phi,Z}(a)=\int_{[G]^1}E_a(x)^Z\,\overline{\Phi^Z(x)}\,dx\),
  where \(E_a=\int_{i\mathfrak a_P^*}a(\lambda)E(\lambda)\,d\lambda\) is a wave packet, has finite
  support \(S\). Here only the consequence used in Lemma 7.5 enters, as hypothesis (a) below: at
  \(Z=0\) the norm-one wave-packet pairing is integrable and vanishes for every test supported in a
  chosen dense open set \(U_0\). The module does not derive (a), and positive relative rank of the
  truncation space alone does not give it (see the section on the scope of the two tested
  hypotheses).
- Lemma 7.5: for \(a\) supported off \(S\), the tested characteristic pairing
  \(\int a(\lambda)\,\Omega^T_{P_0}(E(\lambda),\Phi)^Z\,d\lambda\) tends to \(T_{\Phi,Z}(a)=0\) "from
  Fubini theorem and Lebesgue dominated convergence". This module proves that step.
- Lemma 7.6: the tested regularized pairing tends to zero. Here it is hypothesis (b) below.
  Delorme deduces it from the definition of \(\omega^T_{P_0}\), (7.12) and the rapid decay of
  Fourier transforms of smooth compactly supported functions. For oscillatory terms, the Library
  lemma `Langlands.Analysis.schwartzFourierOscillation` gives decay of this kind when the
  amplitudes are smooth on an open set containing the support of the test and the frequency
  vectors grow at least linearly in the truncation parameter, while the outside factors grow at
  most polynomially.
- Lemma 7.7 (tested form): the tested discrepancy tends to zero for tests supported in
  \(H_c\cap S^c\). This module proves it for tests supported in \(U_0\) and then extends it to all
  tests supported in \(U\), using the comparable increments of Lemma 7.2 (journal p. 26) and
  continuity in the parameter, as Delorme does at the end of the proof of Theorem 7.1 (journal
  p. 32) with (7.27) (journal p. 31).

Delorme's limit is taken as \(\lVert T\rVert\to\infty\) with \(d_{P_0}(T)\ge\delta\lVert T\rVert\)
(journal p. 31) and at a general central point \(Z\); this module works at the unit central point
(`z = 1`, Delorme's \(Z=0\)), which is the form of the tested-limit hypothesis of the assembly.

## Notation

- `fam : StandardParabolicFamily F G` is the Library's standard parabolic data of a group scheme
  `G` over a number field `F` (it carries the connected reductivity of `G`, the maximal split
  torus `fam.T`, the relative coroots and the standard parabolics `fam.P J`).
- `QHaar` is `normOneRationalQuotientHaarMeasure F G`, the Haar measure on the norm-one quotient
  `NormOneRationalQuotient F G` \(=G(F)\backslash G(\mathbb A)^1\) (Delorme's \([G]^1\)). For a
  class `y`, `y.out` is a chosen representative in `normOneSubgroup F G` \(=G(\mathbb A)^1\); the
  functions below are left invariant under `G(F)`, so their values at `y.out` do not depend on
  the choice.
- `fam.truncationRegion hK C T₀ T` is the characteristic region of the truncation parameter `T`
  in the norm-one quotient, and `fam.truncatedPairing hK C T₀ T 1 E Φ` is the integral over it,
  for `QHaar`, of \(y\mapsto E(y.\mathrm{out})\,\overline{\Phi(y.\mathrm{out})}\) (Delorme's
  \(\Omega^T_{P_0}(E,\Phi)\) at \(Z=0\)).
- `fam.IsRegularTruncationParameter R T` means that `T` lies in the real coroot span and
  \(\alpha(T)\ge R\) for every simple relative root \(\alpha\).
- For a linear chart `eT : V fam.T ≃ₗ[ℝ] (Fin nT → ℝ)` and \(\delta>0\), `fam.truncationSector eT δ`
  is the set of `t` with `eT.symm t` in the real coroot span and
  \(\delta\lVert t\rVert\le\alpha(\mathrm{eT}^{-1}t)\) for every simple relative root \(\alpha\)
  (sup norm on `Fin nT → ℝ`). The sector filter is
  \(l_\delta=\) `comap (fun t => ‖t‖) atTop ⊓ 𝓟 (fam.truncationSector eT δ)`.
- `imaginarySlice x` is \((ix_1,\dots,ix_n)\in\mathbb C^n\) for \(x\in\mathbb R^n\).

## The statement

`TestedTruncationLimitOfWavePacketsStatement fam` assumes:

1. positive relative rank: `simpleRelativeRoots fam.i fam.ν` is nonempty;
2. `RealCharacterDual F (fam.P fam.top)` is a finite-dimensional real vector space;

and then quantifies over a subgroup `K` of \(G(\mathbb A)\) with
`hK : IsIwasawaCompact (fam.p fam.bot) K` (no maximality of `K` is assumed), compact factors `C`
for the minimal standard parabolic, `T₀ : V fam.T`, natural numbers `n`, `nT`, a chart `eT` as
above, a family `E : (Fin n → ℝ) → G(𝔸) → ℂ`, a function `Φ : G(𝔸) → ℂ`, functions
`f : V fam.T → (Fin n → ℂ) → ℂ`, a real `R₀` and sets `U U₀ ⊆ ℝⁿ`. Write
\(A(T,x)=\) `fam.truncatedPairing hK C T₀ T 1 (E x) Φ` and
\(\Delta(t,x)=A(\mathrm{eT}^{-1}t,x)-f(\mathrm{eT}^{-1}t)(ix)\). The hypotheses are:

3. `C.compactSubgroup = K` and `ArthurTruncation.IsRationalCovering C`;
4. the characteristic regions cover the quotient: every `q` lies in
   `fam.truncationRegion hK C T₀ T` for some `T`;
5. \((x,g)\mapsto E\,x\,g\) is jointly continuous on \(\mathbb R^n\times G(\mathbb A)\), and every
   `E x` is left invariant under `rationalSubgroup F G` \(=G(F)\);
6. `Φ` is continuous and left invariant under \(G(F)\);
7. `U` and `U₀` are open, `U₀ ⊆ U`, and `U₀` is dense in \(\mathbb R^n\);
8. for every `T` with `fam.IsRegularTruncationParameter R₀ T`, \(x\mapsto f\,T\,(ix)\) is
   continuous on `U`;
9. comparable increments (the increment hypothesis of `TruncationAnalyticAssemblyStatement`):
   for every \(\delta>0\) and bounded \(B_0\subseteq U\) there are \(B\ge0\), \(\varepsilon>0\) with
   \(\operatorname{dist}(\Delta(t,x),\Delta(t+s,x))\le Be^{-\varepsilon\lVert t\rVert}\) for
   \(x\in B_0\), `t`, `s` in the sector, `eT.symm t` regular above `R₀` and
   \(\lVert s\rVert\le\lVert t\rVert\);
10. (a) wave packets: for every smooth (`ContDiff ℝ ∞`) compactly supported
    \(\beta:\mathbb R^n\to\mathbb R\) with topological support in `U₀`, the function
    \[
    y\longmapsto\Bigl(\int_{\mathbb R^n}\beta(x)\,E\,x\,(y.\mathrm{out})\,dx\Bigr)\,
      \overline{\Phi(y.\mathrm{out})}
    \]
    on the norm-one quotient (Lebesgue measure on \(\mathbb R^n\)) is integrable for `QHaar` and
    has integral \(0\);
11. (b) regularized decay: for every \(\delta>0\) and every such \(\beta\) with support in `U₀`,
    \(\int\beta(x)\,f(\mathrm{eT}^{-1}t)(ix)\,dx\to0\) along \(l_\delta\).

The conclusion is the tested-limit hypothesis of `TruncationAnalyticAssemblyStatement` with
`E x` in place of `E (Lm x)`: for every \(\delta>0\) and every smooth compactly supported real
\(\beta\) with topological support in `U`,
\[
\int_{\mathbb R^n}\beta(x)\,\Delta(t,x)\,dx\longrightarrow0\quad\text{along }l_\delta .
\]

## Scope of the two tested hypotheses

In the intended application, `E x` is the continued Eisenstein series at the imaginary parameter
of `x`, `f T` is the extended regularized pairing and `U` is the generic region. Hypothesis (a)
then says exactly that the norm-one wave-packet distribution
\(\beta\mapsto\int_{[G]^1}E_\beta\,\overline{\Phi}\) (Delorme's \(T_{\Phi,0}\)) is given by
integrable pairings and vanishes on all tests supported in the chosen dense open set `U₀ ⊆ U`.
When the spectral parameters form a positive-dimensional slice on which that distribution is
known to have finite support \(S\) (Delorme's Lemma 7.4), one can take `U₀` to be `U` minus
\(S\). Delorme defines \(T_{\Phi,Z}\) using Proposition 5.4 (journal p. 20: a wave packet of a
compactly supported smooth function lies in the Schwartz space of \([G]\)), and the proof of
Lemma 7.4 uses the finite codimension of the ideal of the centre \(Z(\mathfrak g_\infty)\)
annihilating `Φ` and the action of that centre on Eisenstein series by characters; none of these
is proved here.

Positive relative rank of the truncation space (hypothesis 1) alone gives neither (a) nor (b) for
the full spectral parameters. For example, take the full parabolic \(P=G\) with a split centre
and matching nonzero cuspidal data \(\Phi=\varphi\). By the definition of Eisenstein series
(journal p. 2) and since \(H_G=0\) on \([G]^1\) (journal pp. 5–6), \(E_G(\lambda)=\varphi\) on
\([G]^1\), so at \(Z=0\) the distribution is \(\lVert\varphi\rVert^2\) times Lebesgue
integration, with full support on the positive-dimensional central parameter space; if `n = 0`,
a finite exceptional set can exhaust the whole space. In the same example the constant terms
along proper parabolics vanish, and the \(Q=G\) term of (7.8)–(7.12) (journal pp. 24–25) is the
same nonzero norm square for every `T`, so the tested regularized pairing does not tend to zero
either. In an application, such full-parabolic terms that do not oscillate in `T` need a
separate comparison; (a) and (b) are inputs with their own scope.

The finite dimensionality in hypothesis 2 is used only to choose a linear chart of
`RealCharacterDual F (fam.P fam.top)` for the Library lemma `denseTestedTruncationLimit`; the
assembly supplies such a chart (`eZ`).

## The proof

`testedTruncationLimitOfWavePackets` proves the statement.

1. **Regular parameters.** `exists_rootCutoff_for_one_le_norm` (positive rank) gives
   \(R\ge R_0\), \(R>0\) such that every `T` regular above `R` has \(\lVert\mathrm{eT}\,T\rVert\ge1\).
   Eventually along \(l_\delta\), `t` lies in the sector with \(\lVert t\rVert\ge R/\delta\), hence
   `eT.symm t` is regular above `R` (`isRegularTruncationParameter_of_mem_truncationSector`).
2. **Continuity.** The characteristic region is compact
   (`ArthurTruncation.characteristicRegion_compact`, using hypothesis 3), so
   `characteristicPairingContinuity` (hypotheses 5, 6) makes every \(A(T,\cdot)\) continuous; with
   hypothesis 8, \(\Delta(t,\cdot)\) is eventually continuous on `U`.
3. **Lemma 7.5.** Fix \(\beta\) supported in `U₀`. `truncatedPairing_compactSpectralTest`
   (Fubini on the compact product of the support of \(\beta\) and the characteristic region)
   shows that \(x\mapsto\beta(x)A(T,x)\) is integrable and that its integral equals the integral
   over `fam.truncationRegion hK C T₀ T`, for `QHaar`, of the wave-packet integrand of (a). By (a)
   that integrand is integrable on the whole quotient, so `characteristicSectorIntegralLimit`
   (dominated convergence along the sector, using hypotheses 3 and 4) shows that the integrals
   over the characteristic regions tend to the full integral, which is \(0\) by (a).
4. **Lemma 7.7 on `U₀`.** Eventually \(x\mapsto\beta(x)f(\mathrm{eT}^{-1}t)(ix)\) is continuous
   with compact support (hypothesis 8, support in `U₀ ⊆ U`), hence integrable; subtracting the
   limit (b) from the limit of step 3 gives \(\int\beta\,\Delta(t,\cdot)\to0\) for every \(\beta\)
   supported in `U₀`.
5. **Extension to `U`.** `denseTestedTruncationLimit` (module
   `Langlands.Global.AdelicDenseTestedTruncationLimit`), applied to \(\Delta\) as a function
   independent of the central variable, with the linear chart
   `(Module.finBasis ℝ (RealCharacterDual F (fam.P fam.top))).equivFun`, Lebesgue measure,
   the increments of hypothesis 9 (weight exponent \(0\)), the eventual continuity of step 2 and
   the tested limits of step 4, gives the tested limit for every \(\beta\) supported in `U`. That
   lemma first obtains from the increments and the tested limits on `U₀` an exponential pointwise
   bound for \(\Delta(t,\cdot)\) on bounded subsets of `U₀` (Delorme's (7.27) with the vanishing
   of Lemma 7.7), extends it to `U` by continuity and density, and integrates it against \(\beta\).

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Source

P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics **426** (2023),
109107: Theorem 7.1 on journal pp. 25–26; Lemma 7.2 on journal p. 26; the sector limit, (7.27),
the distribution \(T_{\Phi,Z}\) and Lemma 7.4 on journal p. 31; Lemmas 7.5–7.7 and the end of the
proof of Theorem 7.1 on journal p. 32; Proposition 5.4 on journal p. 20. The published PDF is
`delorme-2023-spectral-theorem-langlands`, SHA-256
`9b2e82af72ac45c9745357d475153d43d29ec3e1ea68bf51980acf466110e2df`.
