# Comparable increments for an Eisenstein series and a test form

Lemma 7.2 of Delorme (journal p. 26) is the main step of the proof of Theorem 7.1. For the
Eisenstein series \(E(\lambda)=E(\varphi,\lambda)\) of a square-integrable inducing form and a test
form \(\Phi\), write
\[
\Delta^T_{P_0}(E(\lambda),\Phi)^Z=\Omega^T_{P_0}(E(\lambda),\Phi)^Z-\omega^T_{P_0}(E(\lambda),\Phi)^Z
\]
for the difference between the integral \(\Omega^T\) of \(E(\lambda)^Z\overline{\Phi^Z}\) over the
characteristic region of the cutoff \(T\) and the regularized pairing \(\omega^T\) (journal
p. 26). The lemma says: for \(k_0,\delta>0\) and a bounded subset \(\Lambda\) of the set
\(\mathcal H_c\) there are \(C>0\), \(k\in\mathbb N\) and \(\varepsilon>0\) with
\[
\lvert\Delta^{T+S}_{P_0}(E(\lambda),\Phi)^Z-\Delta^T_{P_0}(E(\lambda),\Phi)^Z\rvert
\le Ce^{-\varepsilon\lVert T\rVert}(1+\lVert Z\rVert)^k
\]
for \(\lambda\in\Lambda\), \(Z\in\mathfrak a_G\), and \(T\), \(S\) strictly \(P_0\)-dominant with
\(d_{P_0}(T)\ge\delta\lVert T\rVert\), \(\lVert S\rVert\le k_0\lVert T\rVert\) and
\(\lVert T_0\rVert\le\lVert T\rVert\).

Delorme's proof runs as follows. The characteristic region of \(T+S\) is the disjoint union of the
shells \(\mathcal C^Q_{T+S,T}\), one for each standard parabolic \(Q\) ((7.13), journal p. 26),
and \(\Omega^{T+S}\) is the sum over \(Q\) of the shell integrals \(I_Q(T,\lambda)^Z\) ((7.20),
journal p. 27). For every proper \(Q\), the pointwise estimates (7.17), (7.18) (journal p. 27),
the tempered estimate for \(\Phi\) and the uniform estimate for Eisenstein series bound
\(I_Q-I^w_Q\) by a function of type (7.21) ((7.22), journal p. 28); by (7.23) and the induction
hypothesis for \(M_Q\), \(I^w_Q-J_Q\) is of type (7.21), where \(J_Q(T,\lambda)^Z\) is a sum over
the standard parabolics \(P_1\subseteq Q\) of regularized integrals of \(p_{P_1}\) (journal
pp. 28–29). For \(Q=G\) one has \(I_G(T,\lambda)^Z=\Omega^T\) and \(J_G(T,\lambda)^Z=\omega^T\)
(journal p. 29). Together this bounds the difference (7.25) between \(\Delta^{T+S}-\Delta^T\) and
\(\sum_QJ_Q(T,\lambda)^Z-\omega^{T+S}\) by a function of type (7.21), and interchanging the sums
over \(Q\) and \(P_1\) shows \(\sum_{Q}J_Q(T,\lambda)^Z=\omega^{T+S}\) (journal p. 30), which proves
the lemma.

In the Library these steps are distributed as follows.

- `HasProperShellDifferenceBounds` (module
  `Langlands.Global.AdelicProperShellComparableIncrements`) records bounds of type (7.21) for all
  proper \(Q\) at once. In it the shell integral is `presentedCharacteristicShellIntegral`. This
  is the integral, over the lifted shell in \(P_Q(F)\backslash G(\mathbb A)^1\) and against the
  quotient Haar measure there, of the integrand pulled back along the projection to
  \(G(F)\backslash G(\mathbb A)^1\). So the predicate bounds the lifted counterpart of
  \(I_Q-J_Q\). The lifted integral equals \(I_Q\) under the hypotheses of
  `measurePreserving_presentedCharacteristicShellProjection`: `C.compactSubgroup = K`, the
  rational covering, and a cutoff above a simple-root threshold. This is the Library's form of
  Delorme's (7.6). Then `properShellDifferenceBoundsOfEisenstein` (module
  `Langlands.Global.AdelicProperShellEisensteinBounds`) proves them for \(E(\lambda)\) and
  \(\Phi\), under the hypotheses listed below, on every subset of an open dense parameter set.
- `comparableIncrements_of_properShellBounds` (same module as `HasProperShellDifferenceBounds`)
  writes the increment of the discrepancy as the sum over the proper standard parabolics of these
  shell differences (`characteristicRegularizedIncrement`, which contains the decomposition (7.13),
  (7.20), the identity \(\sum_Q J_Q=\omega^{T+S}\) and the identification of the lifted shell
  integrals with the integrals over the shells in \([G]\) by
  `measurePreserving_presentedCharacteristicShellProjection`) and concludes the comparable
  increments.
- `TruncationAnalyticAssemblyStatement` (module `Langlands.Global.AdelicTruncationAnalyticAssembly`)
  takes the comparable increments, at the unit central translate and on bounded subsets of the
  generic parameter region, as one of its inputs.

This module connects the three: it produces the comparable-increment input of
`TruncationAnalyticAssemblyStatement` for \(E(\lambda)\) and \(\Phi\) on the generic parameter
region. It applies `properShellDifferenceBoundsOfEisenstein` on the intersection of the generic
region with the open dense set it produces, applies `comparableIncrements_of_properShellBounds`
there, and extends the result to the whole generic region with `denseComparableIncrements`
(module `Langlands.Global.AdelicDenseComparableIncrements`), using the continuity of the
discrepancy in the parameter. The statement is conditional: it keeps every hypothesis of
`ProperShellDifferenceBoundsOfEisensteinStatement` that concerns the parameters (now on the
generic region), and weaker forms of the hypotheses of `TruncationAnalyticAssemblyStatement` on
the data, the continuity of the truncated pairing and the holomorphic function \(f\). They are
weaker because the density of `D` and the local hyperplane presentation of each `f T` are not
assumed.

## Data and notation

The notation is that of the pages of `Langlands.Global.AdelicProperShellEisensteinBounds` and
`Langlands.Global.AdelicTruncationAnalyticAssembly`. In brief:

- `F` is a number field, `G` an affine group scheme over `Spec F` whose structure morphism is
  affine and locally of finite type, and `fam` a standard parabolic family of `G`; its fields give
  the connected reductivity of `G`, the maximal split torus `fam.T`, the relative roots and
  coroots, and the standard parabolics \(P_I\) = `fam.p I` with Levi factors \(M_I\) = `fam.M I`,
  indexed by the standard indices `Idx` (sets of simple relative roots; `fam.bot` is the empty
  set, the index of \(P_0\), and `fam.top` the set of all simple relative roots, the index of
  \(G\)). A standard index `J` is *proper* if `J ≠ fam.top` and *nonempty* if `J.val.Nonempty`.
  For a standard index `J`, `low J = fam.intrinsicStandardFamily J` is the standard parabolic
  family of \(M_J\); for `I ≤ J`, `fam.intrinsicStandardIndex J I hI` is the index of `low J`
  with the simple roots of `I`.
- `rho : MatrixRepresentation G (Fin N)` is a matrix representation, `hsmooth` a smooth structure
  of relative dimension `d` on `G` and `hcalc` an adelic differential commutator for it; on
  \(M_J\) the module uses `rhoM J` (the restriction of `rho` along \(M_J\to P_J\to G\)),
  `hsM J = fam.leviSmooth J` and the commutator `hcM J` built from `hsM J`.
- `K` is a subgroup of \(G(\mathbb A)\) with `hK : IsIwasawaCompact (fam.p fam.bot) K` (`K` is
  compact and \(P_0(\mathbb A)K=G(\mathbb A)\)); `Kinf` is its inverse image in
  \(G(\mathbb A_\infty)\) and `KM J` its inverse image in \(M_J(\mathbb A)\).
- `C` is a choice of compact factors of `G` for the minimal parabolic, with compact subgroup
  `C.compactSubgroup`; `IsRationalCovering C` is Delorme's pair of rational coverings (7.1)
  (journal p. 22).
- `fam.IsTruncationHaarWeight hK vol` says that `vol I > 0` and that the relative coroot
  coordinates carry `vol I` times the relative coroot product measure to the Haar measure of
  \(G(\mathbb A)^1\), for every standard index `I`.
- `fam.intrinsicLeviTruncationParameter J` maps \(T_0\) to \(T_{0,M_Q}=T_0-T_{0,Q}\) (journal
  p. 23); `(low J).TruncationEstimateAtStatement (hKM J) CM T₁ volM` (module
  `Langlands.Global.AdelicCompactTruncationEstimateReduction`) is the conclusion of Theorem 7.1 for
  \(M_J\) with the compact subgroup `KM J`, compact factors `CM`, base point `T₁` and weights
  `volM`.
- `ComplexCharacterParameter F H` and `RealCharacterParameter F H` are the complex and real
  character parameters of \(H\); `imaginaryParameter F H` is \(\mu\mapsto i\mu\).
  `imaginarySlice x` is the point \((i x_j)_j\) of \(\mathbb C^n\) for \(x\in\mathbb R^n\).
- `IsSquareIntegrableInducedForm K … (fam.p P) (fam.iU P) (fam.l P) φ` says that \(\varphi\) lies
  in Delorme's space \(\mathcal A^2_P(G)\); `hKP.eisensteinSeries φ λ` is the Eisenstein series
  \(E(\varphi,\lambda)\) (the unconditional sum of its terms, zero where they are not summable).
  `IsMeromorphicInCoordinatesOn f D` says that `f` is meromorphic in linear coordinates with
  domain of holomorphy `D`. `r.IsRegularParameter hA hT R λ` is \(R\)-regularity of \(\lambda\)
  for the root presentation `r`.
- `IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ` says that \(\Phi\) is an
  automorphic form on \(G(F)\backslash G(\mathbb A)\) for `Kinf` and `rho` (in particular
  continuous and left invariant under \(G(F)\)), transforms under a unitary character of the split
  component \(A_G\), and \(\Phi\,\sigma_{[G]}^{-m}\) is square integrable for some `m` (the
  remark before Lemma 7.10, journal p. 33).
- `fam.IsWeakConstantTerm hsmooth Kinf rho I f χ` says that \(\chi\) is a weak constant term
  \(f^w_{P_I}\) (Definition 3.7, journal p. 13).
- `QG` is the quotient \(G(F)\backslash G(\mathbb A)^1\) with Haar measure `QHaar`
  (`normOneRationalQuotientHaarMeasure F G`) and quotient map `LeftCosetSpace.mk`; for
  \(q\in\) `QG`, \(\dot q\) = `Quotient.out q` is the chosen representative in \(G(\mathbb A)^1\).
- `fam.truncationRegion hK C T₀ T` is the characteristic region \(\mathcal C^G_T\) in `QG`;
  `fam.truncatedPairingIntegrand z E Φ` is \(q\mapsto E(\dot q\exp Z)\overline{\Phi(\dot q\exp Z)}\)
  and `fam.truncatedPairing hK C T₀ T z E Φ` its integral over the characteristic region
  (\(\Omega^T\)); the unit `z = 1` is \(Z=0\).
- `fam.AffineExponentLabels P Q` are affine exponent labels \(\lambda\mapsto A_k\lambda+b_k\);
  `fam.genericParameterRegion P L` is the set of \(\lambda\) at which every coroot value of every
  label is nonzero; `(e Q).IsLabelledBy (L Q) λ` says that every exponent of `e Q` is a label at
  \(\lambda\); `fam.IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK 1 E Φ e` says that the
  data `e` are the finite-twist formulation of the exponential polynomials \(p_{P_I}\) of journal
  p. 15 for the pair \((E,\Phi)\) at the unit central translate;
  `fam.regularizedPairing vol e T` is the finite sum
  \(\sum_Q\operatorname{vol}(Q)\cdot\) `(e Q).regularizedConeIntegral T` over the standard indices
  (module `Langlands.Global.AdelicTruncatedEisensteinPairing`). Here
  `regularizedConeIntegral` is the regularized integral of the exponential polynomial of `e Q` in
  coroot coordinates, with no Haar factor. In Delorme's notation
  \(\omega^T=\sum_Q r^T_Q\) (Theorem 7.1, with (7.8)–(7.12), journal pp. 24–25), and his
  measure on \(\mathfrak a_Q^G\) already puts the factor \(C_Q\) into each \(r^T_Q\). So
  `(e Q).regularizedConeIntegral T` corresponds to \(C_Q^{-1}r^T_Q\), and `fam.regularizedPairing
  vol e T` corresponds to \(\omega^T\) when `vol Q` is Delorme's \(C_Q\).
- `fam.IsSquareIntegrableTwistDecomposition`, `fam.normalizedRelativeLeviSlice` and
  `IsSquareIntegrableOrthogonal` are as on the page of
  `Langlands.Global.AdelicProperShellEisensteinBounds`. In particular
  `IsSquareIntegrableOrthogonal` (module `Langlands.Global.AdelicTemperedVanishingReduction`)
  for a compact subgroup \(K'\), an index \(L\) and a function \(\psi\) says that for every
  square-integrable inducing form \(\varphi\) of \(P_L\) and every point \(a\) of the positive
  split component of \(L\), the function
  \((k',m)\mapsto\varphi(a\,\dot m\,k')\,\overline{\psi(a\,\dot m\,k')}\) on \(K'\) times the
  norm-one rational quotient of \(M_L\) (\(\dot m\) the chosen representative) is integrable for
  the product of the Haar probability measure of \(K'\) and the quotient Haar measure, with
  integral zero: Delorme's pairing (3.7), journal p. 15, over \(M(\mathbb A)^1\times K\) with
  \(dm\,dk\), without its nonzero factor \(e^{-2\rho_P(X)}\).
- `eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)` is a choice of real coordinates;
  `fam.truncationSector eT δ` is the set of `t` with `eT.symm t` in the coroot span and
  \(\alpha(\mathrm{eT}^{-1}t)\ge\delta\lVert t\rVert\) for every simple relative root;
  `fam.IsRegularTruncationParameter R₀ T` says that `T` is in the coroot span with
  \(\alpha(T)\ge R_0\) for every simple relative root.
- `fam.characteristicShellPoints J hK C T₀ T S` is the set of norm-one points of the shell of `J`
  between the cutoffs `T` and `T + S`; `fam.minimalShellHalfModulus hK g` is the half-modulus
  \(\delta_{P_0}^{1/2}\) at the Iwasawa height of `g`; write \(w(g)\) for its norm.
- `fam.HasWeakShellRemainderData hK C eT Q T₀ R₀ vol u v data δ B₀` is the weak remainder data of
  the shell of `Q` (module `Langlands.Global.AdelicProperShellRemainderBounds`), as on the page of
  `Langlands.Global.AdelicProperShellEisensteinBounds`.

## The statement

**`EisensteinComparableIncrementsStatement fam hK C rho hsmooth hcalc`** says: assume

1. `IntertwiningSquareIntegrableExpansionStatement`, `EisensteinWeakBruhatConstantTermStatement`
   (Delorme (4.3), journal p. 16) and `EisensteinImaginaryContinuationStatement`, each for all
   its data;
2. `0 < N` and `IsClosedSubgroup rho` (a closed matrix embedding);
3. `IsMaximalCompactSubgroup F G K`, and for every standard index `L` of `fam` the inverse image
   of `K` in \(M_L(\mathbb A)\) is a maximal compact subgroup of \(M_L(\mathbb A)\);
4. `C.compactSubgroup = K` and `IsRationalCovering C`;
5. `hKM : ∀ J, IsIwasawaCompact ((low J).p (low J).bot) (KM J)`;
6. `vol` with `fam.IsTruncationHaarWeight hK vol`;
7. `T₀ : V fam.T` such that for every proper nonempty standard index `J` there are compact
   factors `CM` of `low J` and weights `volM` with `IsRationalCovering CM`,
   `(low J).IsTruncationHaarWeight (hKM J) volM` and
   `(low J).TruncationEstimateAtStatement (hKM J) CM (fam.intrinsicLeviTruncationParameter J T₀)
   volM` (the induction hypothesis);
8. a standard index `P` and \(\varphi\) with `IsSquareIntegrableInducedForm K hK.isCompact rho
   hsmooth hcalc (fam.p P) (fam.iU P) (fam.l P) φ`, and `hKP : IsIwasawaCompact (fam.p P) K`;
9. a root presentation `r` of `fam.p P` with its Levi and split component in the family, whose
   maximal split torus is a subgroup (`Mono`), whose relative Weyl group is finite (`Fintype`)
   and whose split component maps injectively to that torus (`Mono`), together with `hA`, `hT`:
   the split component of `fam.p P` and the torus of `r` are split tori;
10. `E : ComplexCharacterParameter F (fam.P P) → G(𝔸) → ℂ` and a set `DE` of parameters such that
    `DE` contains every imaginary parameter, every \(\lambda\mapsto E(\lambda)(g)\) is meromorphic
    in coordinates with domain `DE`, and there is \(R\) with \(E(\lambda)=E(\varphi,\lambda)\)
    for every `r`-regular \(\lambda\) beyond \(R\);
11. a complex-linear isomorphism `ec : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F (fam.P P)`
    and a real-linear isomorphism `eI : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P P)`
    with `ec (imaginarySlice x) = imaginaryParameter F (fam.P P) (eI x)` for every `x`, and
    `eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)`;
12. `Φ : G(𝔸) → ℂ` with `IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ`.

Then there is \(R_1>0\) such that the following holds for every \(R_0\ge R_1\) with
\(\alpha(T_0)\le R_0\) for every simple relative root \(\alpha\), all labels
`L : ∀ Q, fam.AffineExponentLabels P Q`, data
`e₀ : (Fin n → ℝ) → ∀ Q, fam.UnitaryPairingExpansion Q`, sets `D ⊆ ℂⁿ` and functions
`f : V fam.T → (Fin n → ℂ) → ℂ`. Write
\(L_m(x)\) = `ec (imaginarySlice x)`, \(U\) = `{x | Lm x ∈ fam.genericParameterRegion P L}`,
\(A(T,x)\) = `fam.truncatedPairing hK C T₀ T 1 (E (Lm x)) Φ` and
\[
\Delta_t(t,x)=A(\mathrm{eT}^{-1}t,x)-f(\mathrm{eT}^{-1}t)(\text{imaginarySlice }x).
\]
Assume

- (a) `D` is open and `imaginarySlice ⁻¹' D = U`;
- (b) for every \(x\in U\),
  `fam.IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK 1 (E (Lm x)) Φ (e₀ x)` and
  `(e₀ x Q).IsLabelledBy (L Q) (Lm x)` for every `Q`;
- (c) for every `T` with `fam.IsRegularTruncationParameter R₀ T`, \(x\mapsto A(T,x)\) is
  continuous and, for every `x`, `fam.truncatedPairingIntegrand 1 (E (Lm x)) Φ` is integrable on
  `fam.truncationRegion hK C T₀ T`;
- (d) for every such `T`, `f T` is holomorphic on `D` and
  `f T (imaginarySlice x) = fam.regularizedPairing vol (e₀ x) T` for every \(x\in U\);
- (e) *orthogonality of the sliced remainders*: for every proper nonempty `J`, every \(x\in U\),
  every `I ≤ J`, every weak constant term `EI` of \(E(L_m(x))\) along \(P_I\), every finite-twist
  decomposition \((s,\varphi_I)\) of `EI` and all `y`, `k ∈ K`, the function
  `fam.normalizedRelativeLeviSlice y k (EI - ∑ λ ∈ s, hKI.parameterTwist (φI λ) λ)` satisfies
  `(low J).IsSquareIntegrableOrthogonal (KM J) … (rhoM J) (hsM J) (hcM J)` along
  `fam.intrinsicStandardIndex J I hI` (`hKI = fam.isIwasawaCompact_index hK I`): with `y` and
  `k` fixed, the pairing of the slice with every square-integrable inducing form of that index of
  `low J`, at every positive split point, is integrable on `KM J` times the norm-one rational
  quotient of the Levi of that index, for the product of the Haar probability measure of `KM J`
  and the quotient Haar measure, with integral zero;
- (m) *the minimal shell*: for every \(\delta>0\) and every bounded \(B_0\subseteq U\),
  `fam.HasWeakShellRemainderData hK C eT fam.bot T₀ R₀ vol u v e₀ δ B₀` for the functions
  \(u_x(q)=E(L_m(x))(\dot q)\) and \(v(q)=\Phi(\dot q)\) on `QG`, evaluated at the chosen
  representatives;
- (g) *pointwise bounds on the other proper shells*: for every \(\delta>0\), every bounded
  \(B_0\subseteq U\) and every proper nonempty `J` there are \(M_b>0\), \(\varepsilon_b>0\) and
  \(p\in\mathbb N\) such that for every \(x\in B_0\), every weak constant term \(\chi\) of
  \(E(L_m(x))\) and every weak constant term \(\chi_\Phi\) of \(\Phi\) along \(P_J\), all `t`, `s`
  in `fam.truncationSector eT δ` with `eT.symm t` regular above \(R_0\) and
  \(\lVert s\rVert\le\lVert t\rVert\), and every `g` in
  `fam.characteristicShellPoints J hK C T₀ (eT.symm t) (eT.symm s)`,
  \[
  \lvert E(L_m(x))(g)\rvert,\ \lvert\Phi(g)\rvert\le w(g)\,M_b(1+\lVert t\rVert)^p,\qquad
  \lvert E(L_m(x))(g)-\chi(g)\rvert,\ \lvert\Phi(g)-\chi_\Phi(g)\rvert
    \le w(g)\,M_b e^{-\varepsilon_b\lVert t\rVert}.
  \]

Then for every \(\delta>0\) and every bounded \(B_0\subseteq U\) there are \(B\ge0\) and
\(\varepsilon>0\) such that
\[
\operatorname{dist}\bigl(\Delta_t(t,x),\Delta_t(t+s,x)\bigr)\le Be^{-\varepsilon\lVert t\rVert}
\]
for every \(x\in B_0\) and all `t`, `s` in `fam.truncationSector eT δ` with `eT.symm t` regular
above \(R_0\) and \(\lVert s\rVert\le\lVert t\rVert\). The theorem `eisensteinComparableIncrements`
proves `EisensteinComparableIncrementsStatement fam hK C rho hsmooth hcalc`.

\(R_1\) is chosen before \(R_0\), `L`, `e₀`, `D` and `f`; it depends on the data 1–12. Compare
with `TruncationAnalyticAssemblyStatement` (module
`Langlands.Global.AdelicTruncationAnalyticAssembly`) for the same \(R_0\), `L`, `e₀`, `D`, `f`,
`ec`, `eT`, `E` and `Φ`. The assembly's own hypotheses imply (a)–(d). They are stronger: the
assembly also requires positive relative rank (`(simpleRelativeRoots fam.i fam.ν).Nonempty`),
`0 < R₀`, that `D` is dense, and that each `f T` at a regular cutoff `T` satisfies
`HasImaginaryHyperplanePresentation (f T) D`, a local presentation by imaginary hyperplanes. It
also requires, for every standard index `Q`, every label `k` of `L Q` and every relative simple
root `α` of `Q`, a point `x` of the real coordinate space with
`fam.corootValue Q ((L Q).label k (ec (imaginarySlice x))) α ≠ 0`, so that no coroot value of
any label vanishes identically on the imaginary slice. It further requires the central
covariance of `E (Lm x)` and `Φ` (for every `z`, `a z` is differentiable,
`fam.centralTranslate z (E (Lm x)) = a z (imaginarySlice x) • E (Lm x)`,
`fam.centralTranslate z Φ = b z • Φ` and `‖a z (imaginarySlice x) * conj (b z)‖ = 1`), and the
tested limit: for every `δ > 0` and every smooth compactly supported real `β` with
`tsupport β ⊆ U`, the integral `∫ β x • Δ t x` tends to `0` as `‖t‖ → ∞` inside
`fam.truncationSector eT δ`. This statement does not use those extra conditions. Its
conclusion is exactly the assembly's comparable-increment hypothesis for these data. The
statement does not assert that data with the hypotheses exist. Since
\(E(L_m(x))\) and \(\Phi\) are left invariant under \(G(F)\) (see the proof), the values
\(u_x(q)\), \(v(q)\) in (m) do not depend on the choice of representatives, and
\(u_x([g])=E(L_m(x))(g)\), \(v([g])=\Phi(g)\) for \(g\in G(\mathbb A)^1\). Weak constant terms
along a fixed index are unique (`IsWeakConstantTerm.unique`, module
`Langlands.Global.AdelicWeakConstantTermDirectness`), and they exist for \(\Phi\) and, along
every proper nonempty index, for \(E(L_m(x))\) (see the proof), so (g) is a condition on the
weak constant terms and is not vacuous.

*Relation to the source.* \(\Delta_t(t,x)\) is Delorme's \(\Delta^T_{P_0}(E(\lambda),\Phi)^Z\) at
\(\lambda=L_m(x)\in i\mathfrak a_P^*\), \(T=\mathrm{eT}^{-1}t\) and \(Z=0\), when `f T` agrees with
\(\omega^T\) on the generic region as in (d); the conclusion is Lemma 7.2 at \(Z=0\) in the form
used by `TruncationAnalyticAssemblyStatement`: \(S=\mathrm{eT}^{-1}s\) lies in a sector of margin
\(\delta\), \(\lVert s\rVert\le\lVert t\rVert\) (Delorme's \(k_0=1\)), \(T\) is regular above
\(R_0\), and \(\lambda\) ranges over bounded subsets of the generic region (which, for Delorme's
labels, lies in \(\mathcal H_c\) by (7.12)) rather than over bounded subsets of
\(\mathcal H_c\). The hypotheses (e), (m), (g) are those of
`ProperShellDifferenceBoundsOfEisensteinStatement`, required here on the generic region; (g)
stands for (7.17), (7.18) (journal p. 27) and the polynomial bounds of the tempered estimate for
\(\Phi\) and of the uniform estimate for Eisenstein series, with the weight \(w(g)\) in place of
\(e^{\rho(X)}\) and without the central variable \(Z\); for the minimal parabolic \(Q=P_0\)
Delorme uses the base case \(\dim\mathfrak a_0^{M_0}=0\) of the induction (journal p. 26), and
the corresponding weak remainder data (m) are a hypothesis. Hypothesis (e) is not stated
separately by Delorme. The module proves no analytic fact about Eisenstein series beyond the
Library theorems it applies and its Lean hypotheses.

## The proof

- *Weak constant terms of \(\Phi\).* By `logSquareIntegrableWeakConstantTermExistence_of_automorphy`
  (module `Langlands.Global.AdelicWeakConstantTermAssembly`), applied with the exponent
  decomposition `adelicNormalizedExponentDecompositionReduction parabolicHarishChandraFiniteness`
  and the constant-term automorphy `constantTermAutomorphy`, \(\Phi\) has a weak constant term
  `ψΦ Q` along every standard index `Q`.
- *Thresholds.* `properShellDifferenceBoundsOfEisenstein` (with hypotheses 1–3, the rational
  covering of 4, 5–10, `eI`, `eT`, \(\Phi\), `ψΦ`) gives weak constant terms `ψ J x` of
  \(E(i\,\mathrm{eI}(x))\) along every proper nonempty `J`, an open dense set `Ug` and a threshold
  `Rl` such that the proper shell bounds hold on every \(W\subseteq\) `Ug` under its hypotheses.
  `comparableIncrements_of_properShellBounds` (with `C.compactSubgroup = K` and the rational
  covering) gives a threshold `Rc > 0`. Put \(R_1=\max(\mathrm{Rc},\mathrm{Rl})\).
- *Automorphy and measurability.* For every `x`, \(L_m(x)=i\,\mathrm{eI}(x)\) is an imaginary
  parameter, so it lies in `DE`, and `eisensteinHolomorphyAutomorphy` (with
  `eisensteinMeromorphicContinuation`) shows that \(E(L_m(x))\) is an automorphic function for
  \(G(F)\); in particular it is continuous and left invariant under \(G(F)\). The same holds for
  \(\Phi\) by hypothesis 12. Hence \(q\mapsto E(L_m(x))(\dot q)\) and \(q\mapsto\Phi(\dot q)\) are
  continuous on `QG` (their composites with the open quotient map are the restrictions to
  \(G(\mathbb A)^1\)), hence measurable, and \(u_x([g])=E(L_m(x))(g)\), \(v([g])=\Phi(g)\) for
  norm-one `g` (`LeftCosetSpace.out_mk_of_invariant`).
- *The proper shell bounds on \(W\).* Let \(W=U\cap\) `Ug`. The data `e₀ x` are regular for
  \(x\in U\), since their exponents are labels at a point of the generic region
  (`isRegular_of_mem_genericParameterRegion`). Rewriting \(E(i\,\mathrm{eI}(x))=E(L_m(x))\),
  hypotheses (b), (e), (m) restrict to \(W\), and (g), applied with \(\chi\) = `ψ J x` and
  \(\chi_\Phi\) = `ψΦ J` and the identities of the previous step, gives the pointwise bounds at
  the classes of the shell points. `properShellDifferenceBoundsOfEisenstein` gives
  `fam.HasProperShellDifferenceBounds hK C eT T₀ R₀ vol (fun x q => u x q * star (v q)) e₀ W`.
- *The comparable increments on \(W\).* The central translate by the unit is the identity, so
  `fam.truncatedPairingIntegrand 1 (E (Lm x)) Φ` is \(q\mapsto u_x(q)\overline{v(q)}\) and
  \(A(T,x)\) is its integral over the characteristic region. `comparableIncrements_of_properShellBounds`
  at \(R_0\ge\mathrm{Rc}\), with the integrability (c), the regularity of the data, the values (d)
  of \(f\) at `imaginarySlice x` and the proper shell bounds on \(W\), gives the increment bound for
  \(\Delta_t\) on every bounded subset of \(W\).
- *From \(W\) to \(U\).* \(U\) is the preimage of the open set `D` under the continuous map
  `imaginarySlice` (`continuous_imaginarySlice`), hence open; since `Ug` is dense,
  \(U=U\cap\overline{\mathrm{Ug}}\subseteq\overline{W}\) (`IsOpen.inter_closure`). For `eT.symm t`
  regular above \(R_0\), \(\Delta_t(t,\cdot)\) is continuous on \(U\): \(A(\mathrm{eT}^{-1}t,\cdot)\)
  is continuous by (c), and \(x\mapsto f(\mathrm{eT}^{-1}t)(\text{imaginarySlice }x)\) is continuous
  on \(U\) because `f T` is holomorphic, hence continuous, on `D` and `imaginarySlice` maps \(U\)
  into `D`. `denseComparableIncrements` with \(W\subseteq U\subseteq\overline W\) concludes.

## Source

P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107,
[doi:10.1016/j.aim.2023.109107](https://doi.org/10.1016/j.aim.2023.109107): Definition 3.7
(journal p. 13); the pairings \(p_P\) (journal p. 15); (4.3) (journal p. 16); (7.1) (journal
p. 22); \(T_{0,M_Q}\) (journal p. 23); Theorem 7.1, \(\Delta^T_{P_0}\) and the base case of the
induction (journal pp. 25–26); Lemma 7.2 and (7.13) (journal p. 26); (7.17), (7.18), (7.20)
(journal p. 27); (7.21), (7.22), (7.23) (journal p. 28); \(J_Q(T,\lambda)^Z\) (journal pp. 28–29);
(7.25) and \(\sum_Q J_Q(T,\lambda)^Z=\omega^{T+S}\) (journal p. 30); the remark before Lemma 7.10
(journal p. 33). The passage from a dense subset of the generic region to the whole region by
continuity is derived content of this module.
