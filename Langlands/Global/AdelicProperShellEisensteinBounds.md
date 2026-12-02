# Proper shell differences for an Eisenstein series and a test form

In the proof of Lemma 7.2 (journal p. 26), Delorme decomposes the characteristic region of the
cutoff \(T+S\) into the disjoint shells \(\mathcal C^Q_{T+S,T}\), one for each standard parabolic
\(Q\) ((7.13), journal p. 26), and writes the characteristic integral at \(T+S\) as the sum over
\(Q\) of the shell integrals \(I_Q(T,\lambda)^Z\) of \(E(\lambda)\overline{\Phi}\) ((7.20),
journal p. 27). For every proper \(Q\) he then proceeds in two steps.

1. "It follows from (7.17), (7.18), as well as the tempered estimate for \(\Phi\) and the uniform
   estimate for Eisenstein series (cf. Proposition 4.1)" that the difference (7.22) of
   \(I_Q(T,\lambda)^Z\) and the integral \(I^w_Q(T,\lambda)^Z\) of the product of the weak
   constant terms \(E(\lambda)^w_Q\,\overline{\Phi^w_Q}\) over the same shell is bounded by a
   function of type (7.21) (journal p. 28); (7.17) and (7.18) (journal p. 27) are pointwise
   bounds for \(\Phi-\Phi^w_Q\) and \(E(\lambda)-E(\lambda)^w_Q\) on the shell.
2. By (7.23) (journal p. 28), \(I^w_Q(T,\lambda)^Z\) is an integral over
   \(\mathfrak a_Q^{G,++}(T+S,T)\times K\) of truncated Levi pairings; the induction hypothesis
   (Theorem 7.1 for \(M_Q\)) bounds its difference with \(J_Q(T,\lambda)^Z\) by a function of type
   (7.21), and \(J_Q(T,\lambda)^Z\) is written as a sum over the standard parabolics
   \(P_1\subseteq Q\) of regularized integrals of the exponential polynomials \(p_{P_1}\)
   (journal pp. 28–29).

The predicate `HasProperShellDifferenceBounds` of the module
`Langlands.Global.AdelicProperShellComparableIncrements` records the outcome of both steps for all
proper shells at once: on every bounded set of parameters, the shell integral minus the weighted
relative face integrals of the given data is bounded by \(B e^{-\varepsilon\lVert t\rVert}\),
uniformly over the proper standard indices. There the shell integral of \(Q\) is taken over the
lifted shell in \(P_Q(F)\backslash G(\mathbb A)^1\), not over the shell in \([G]\); see the
notation section. The predicate `HasWeakShellRemainderData` of the
module `Langlands.Global.AdelicProperShellRemainderBounds` records the same for one shell,
through pointwise bounds and the weak shell integral, and `properShellRemainderBounds` (same
module) shows that the weak remainder data on every proper shell give
`HasProperShellDifferenceBounds`.

This module proves `HasProperShellDifferenceBounds` for the Eisenstein series
\(E(\lambda)=E(\varphi,\lambda)\) of a square-integrable inducing form at imaginary parameters
\(\lambda\) and a test form \(\Phi\). For each proper standard index \(J\) other than the minimal
one, `weakShellRemainderDataOfEisenstein` (module
`Langlands.Global.AdelicWeakShellEisensteinRemainder`) supplies the weak remainder data on a
parameter set `Good J` that is open and dense; this module intersects these finitely many sets,
constructs the auxiliary Haar scalars and coordinates that `weakShellRemainderDataOfEisenstein`
takes as data, and applies `properShellRemainderBounds`. The shell of the minimal standard
parabolic \(P_0\) (index `fam.bot`, the empty set of simple roots) is not treated by
`weakShellRemainderDataOfEisenstein`, which requires a nonempty index; its weak remainder data
are a hypothesis of this module.

The statement is conditional. It assumes `IntertwiningSquareIntegrableExpansionStatement`,
`EisensteinWeakBruhatConstantTermStatement` (Delorme (4.3), journal p. 16) and
`EisensteinImaginaryContinuationStatement` as hypotheses, and the truncation estimate for every
Levi factor \(M_J\) of a proper standard parabolic \(P_J\ne P_0\) (the induction hypothesis). For
the parameters of an arbitrary subset `W` of the produced set `U` it moreover assumes that the
given ambient data are weak pairing expansions and regular, that the sliced remainders of the finite-twist decompositions of
the weak constant terms of \(E(\lambda)\) are orthogonal along the lower indices, the weak
remainder data on the minimal shell, and the pointwise bounds of type (7.17), (7.18) on the other
proper shells. The module proves none of these.

## Data and notation

The notation is that of the pages of `Langlands.Global.AdelicWeakShellEisensteinRemainder` and
`Langlands.Global.AdelicProperShellRemainderBounds`. In brief:

- `F` is a number field, `G` an affine group scheme over `Spec F` whose structure morphism is
  affine and locally of finite type, and `fam` a standard parabolic family of `G`; its fields give
  the connected reductivity of `G`, the maximal split torus `fam.T`, the relative roots and
  coroots, and the standard parabolics \(P_I\) = `fam.p I` with Levi factors \(M_I\) = `fam.M I`,
  indexed by the standard indices `Idx` (sets of simple relative roots; `fam.bot` is the empty
  set, the index of \(P_0\), and `fam.top` the set of all simple relative roots, the index of
  \(G\)). A standard index `J` is *proper* if `J ≠ fam.top` and *nonempty* if `J.val.Nonempty`.
  For a standard index `J`, `low J = fam.intrinsicStandardFamily J` is the standard parabolic
  family of \(M_J\), with standard indices `IdxL J`; for `I ≤ J`,
  `fam.intrinsicStandardIndex J I hI` is the index of `low J` with the simple roots of `I`.
- `rho : MatrixRepresentation G (Fin N)` is a matrix representation, `hsmooth` a smooth structure
  of relative dimension `d` on `G` and `hcalc` an adelic differential commutator for it; on
  \(M_J\) the module uses `rhoM J` (the restriction of `rho` along \(M_J\to P_J\to G\)),
  `hsM J = fam.leviSmooth J` and the commutator `hcM J` built from `hsM J`.
- `K` is a subgroup of \(G(\mathbb A)\) with `hK : IsIwasawaCompact (fam.p fam.bot) K` (`K` is
  compact and \(P_0(\mathbb A)K=G(\mathbb A)\)); `Kinf` is its inverse image in
  \(G(\mathbb A_\infty)\) and `KM J` its inverse image in \(M_J(\mathbb A)\).
- `C` is a choice of compact factors of `G` for the minimal parabolic; `IsRationalCovering C` is
  Delorme's pair of rational coverings (7.1) (journal p. 22).
- `fam.IsTruncationHaarWeight hK vol` (module `Langlands.Global.AdelicTruncationHaarWeight`) says
  that `vol I > 0` and that the relative coroot coordinates carry `vol I` times the relative
  coroot product measure to the Haar measure of \(G(\mathbb A)^1\), for every standard index `I`;
  `(low J).IsTruncationHaarWeight (hKM J) volM` is the same for \(M_J\).
- `fam.intrinsicLeviTruncationParameter J` projects `V fam.T` onto the coroot span of \(M_J\); it
  maps \(T_0\) to \(T_{0,M_Q}=T_0-T_{0,Q}\) (journal p. 23).
  `(low J).TruncationEstimateAtStatement (hKM J) CM T₁ volM` (module
  `Langlands.Global.AdelicCompactTruncationEstimateReduction`) is the conclusion of Theorem 7.1
  for \(M_J\) with the compact subgroup `KM J`, compact factors `CM`, base point `T₁` and weights
  `volM`.
- `ComplexCharacterParameter F H` and `RealCharacterParameter F H` are the complex and real
  character parameters of \(H\); `imaginaryParameter F H` is \(\mu\mapsto i\mu\).
- `IsSquareIntegrableInducedForm K … (fam.p P) (fam.iU P) (fam.l P) φ` says that \(\varphi\) lies
  in Delorme's space \(\mathcal A^2_P(G)\) of the standard parabolic `fam.p P`;
  `hKP.eisensteinSeries φ λ` is the Eisenstein series \(E(\varphi,\lambda)\) (the unconditional
  sum of its terms, zero where they are not summable). `IsMeromorphicInCoordinatesOn f D` says
  that `f` is meromorphic in linear coordinates with domain of holomorphy `D`.
  `r.IsRegularParameter hA hT R λ` is \(R\)-regularity of \(\lambda\) for the root presentation
  `r` of `fam.p P`.
- `IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ` says that \(\Phi\) is an
  automorphic form on \(G(F)\backslash G(\mathbb A)\) for `Kinf` and `rho`, transforms under a
  unitary character of the split component \(A_G\), and \(\Phi\,\sigma_{[G]}^{-m}\) is square
  integrable for some `m` (the remark before Lemma 7.10, journal p. 33).
- `fam.IsWeakConstantTerm hsmooth Kinf rho I f χ` says that \(\chi\) is a weak constant term
  \(f^w_{P_I}\) (Definition 3.7, journal p. 13). By `IsWeakConstantTerm.unique` (module
  `Langlands.Global.AdelicWeakConstantTermDirectness`) two weak constant terms of the same
  function along the same index are equal.
- `fam.IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK 1 E Φ e`,
  `(e I).IsRegular`, `fam.IsSquareIntegrableTwistDecomposition`,
  `fam.normalizedRelativeLeviSlice` and `IsSquareIntegrableOrthogonal` are as on the page of
  `Langlands.Global.AdelicWeakShellEisensteinRemainder`: the finite-twist formulation of the
  exponential polynomials \(p_{P_I}\) of journal p. 15 at the trivial central translate, the
  nonvanishing of every coroot value of every listed exponent, the decomposition of a weak
  constant term into finitely many twists of forms of \(\mathcal A^2_{P_I}(G)\) plus a remainder
  orthogonal to \(\mathcal A^2_{P_I}(G)\), the normalized slice
  \(m\mapsto\delta_{P_J}^{1/2}(a_y m)^{-1}f(a_y\,m\,k)\) on \(M_J(\mathbb A)\), and the
  orthogonality condition `IsSquareIntegrableOrthogonal` (module
  `Langlands.Global.AdelicTemperedVanishingReduction`). For a standard family with compact
  subgroup \(K'\), an index \(L\) and a function \(\psi\), it says: for every square-integrable
  inducing form \(\varphi\) of \(P_L\) (`IsSquareIntegrableInducedForm` for \(K'\), `rho`,
  `hsmooth`, `hcalc`) and every point \(a\) of the positive split component of \(L\), the
  function \((k',m)\mapsto\varphi(a\,\dot m\,k')\,\overline{\psi(a\,\dot m\,k')}\) on
  \(K'\times M_L(F)\backslash M_L(\mathbb A)^1\) is integrable for the product of the Haar
  probability measure of \(K'\) and the quotient Haar measure of the norm-one rational Levi
  quotient, and its integral for that measure is zero. Here \(\dot m\) is the chosen
  representative (`Quotient.out`) of the class \(m\). This is the vanishing of Delorme's
  normalized pairing \((\varphi,\psi)^X_P\) (journal p. 15, (3.7)), whose integral is over
  \(M(\mathbb A)^1\times K\) with \(dm\,dk\), without its nonzero factor \(e^{-2\rho_P(X)}\). In
  hypothesis (e) below this condition is required of the normalized slices of the weak
  remainders, in the lower family `low J` of \(M_J\): the compact subgroup is `KM J`, the index is
  `fam.intrinsicStandardIndex J I hI` of `low J`, the Levi quotient is that of the Levi of this
  index, and the slice parameters `y` and the outer \(k\in K\) are fixed, so the compact
  variable \(k'\in\) `KM J` of the pairing is a separate integration variable.
- `QG` is the quotient \(G(F)\backslash G(\mathbb A)^1\) with quotient map `LeftCosetSpace.mk`;
  for \(g\in G(\mathbb A)^1\) write \([g]\) for its class.
- `eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)` is a choice of real coordinates;
  `fam.truncationSector eT δ` is the set of `t` with `eT.symm t` in the coroot span and
  \(\alpha(\mathrm{eT}^{-1}t)\ge\delta\lVert t\rVert\) for every simple relative root;
  `fam.IsRegularTruncationParameter R₀ T` says that `T` is in the coroot span with
  \(\alpha(T)\ge R_0\) for every simple relative root.
- `fam.characteristicShellPoints J hK C T₀ T S` is the set of points of \(G(\mathbb A)^1\) built
  from the compact factors whose height lies in the shell of `J` between the cutoffs `T` and
  `T + S` (module `Langlands.Global.AdelicCharacteristicShellMeasure`);
  `fam.presentedCharacteristicShellLift J hK C T₀ T S` is the image of these points in the
  quotient \(P_J(F)\backslash G(\mathbb A)^1\) of `G(𝔸)¹` by the rational points of the norm-one
  part of `fam.p J`. `fam.presentedCharacteristicShellIntegral hK C J T₀ T S f` (module
  `Langlands.Global.AdelicCharacteristicRegularizedIncrement`) is the integral of
  \(f\circ\mathrm{pr}_J\) over this lifted shell. Here \(\mathrm{pr}_J\) is the natural projection
  \(P_J(F)\backslash G(\mathbb A)^1\to G(F)\backslash G(\mathbb A)^1\), and the measure is the
  quotient of the ambient Haar measure on \(P_J(F)\backslash G(\mathbb A)^1\). It is not by
  definition an integral over a subset of `QG`. The comparison with the shell in `QG` is made by
  `measurePreserving_presentedCharacteristicShellProjection` (module
  `Langlands.Global.AdelicCharacteristicShellMeasure`). Assume `C.compactSubgroup = K` and
  `IsRationalCovering C`, and fix `T₀`. Then there is \(R>0\) such that whenever every simple
  relative root is at least \(R\) at the cutoff, \(\mathrm{pr}_J\) carries the restricted quotient
  measure on the lifted shell to the restriction of the Haar measure of `QG` to the image shell
  `characteristicShellRegion … J T₀ T S`. This module does not use that comparison, and its
  conclusion is about the lifted integral.
- `fam.minimalShellHalfModulus hK g` (module
  `Langlands.Global.AdelicCharacteristicShellErrorIntegral`) is the half-modulus
  \(\delta_{P_0}^{1/2}\) at the Iwasawa height of `g` for \(P_0\) and `K`; write \(w(g)\) for its
  norm. It takes the place of Delorme's factor \(e^{\rho(X)}\) in (7.17), (7.18).
- `fam.HasWeakShellRemainderData hK C eT Q T₀ R₀ vol u v data δ B₀` (module
  `Langlands.Global.AdelicProperShellRemainderBounds`) is the weak remainder data of the shell of
  `Q`, for the sector of margin \(\delta\) and the parameters of \(B_0\): measurable functions
  `u₀ x`, `v₀` on \(P_Q(F)\backslash G(\mathbb A)^1\) and constants with polynomial bounds for
  `u x`, `v` and exponentially small differences `u x - u₀ x`, `v - v₀` at the shell points, and an
  exponentially small difference between the integral of \(u_{0,x}\overline{v_0}\) over the lifted
  shell and the weighted relative face integrals of `data x I`, `I ≤ Q`.
- `fam.HasProperShellDifferenceBounds hK C eT T₀ R₀ vol f data U` (module
  `Langlands.Global.AdelicProperShellComparableIncrements`) says: for every \(\delta>0\) and
  every bounded \(B_0\subseteq U\) there are \(B\ge0\) and \(\varepsilon>0\) such that for every
  proper standard index `Q`, every \(x\in B_0\) and all `t`, `s` in `fam.truncationSector eT δ`
  with `eT.symm t` regular above \(R_0\) and \(\lVert s\rVert\le\lVert t\rVert\),
  \[
  \Bigl\lVert\int_{\widetilde{\mathrm{Sh}}_Q}f_x\circ\mathrm{pr}_Q
    -\sum_{I\le Q}\operatorname{vol}(I)\,A^x_{I,Q}(\mathrm{eT}^{-1}t,\mathrm{eT}^{-1}s)\Bigr\rVert
    \le B\,e^{-\varepsilon\lVert t\rVert},
  \]
  where the integral is `fam.presentedCharacteristicShellIntegral hK C Q T₀ (eT.symm t)
  (eT.symm s) (f x)`: the integral over the lifted shell
  \(\widetilde{\mathrm{Sh}}_Q\) = `fam.presentedCharacteristicShellLift Q hK C T₀ (eT.symm t)
  (eT.symm s)` in \(P_Q(F)\backslash G(\mathbb A)^1\), against the quotient Haar measure there,
  of `f x` pulled back along \(\mathrm{pr}_Q\). Also \(A^x_{I,Q}(T,S)\) = `(data x I).relativeFaceIntegral hIQ T S` is the
  relative face integral of `data x I` (module `Langlands.Global.AdelicRegularizedPairingIncrement`).

## The statement

**`ProperShellDifferenceBoundsOfEisensteinStatement fam hK C rho hsmooth hcalc`** says: assume

1. `IntertwiningSquareIntegrableExpansionStatement`, `EisensteinWeakBruhatConstantTermStatement`
   and `EisensteinImaginaryContinuationStatement`, each for all its data;
2. `0 < N` and `IsClosedSubgroup rho` (a closed matrix embedding);
3. `IsMaximalCompactSubgroup F G K`, and for every standard index `L` of `fam` the inverse image
   of `K` in \(M_L(\mathbb A)\) is a maximal compact subgroup of \(M_L(\mathbb A)\);
4. `IsRationalCovering C`;
5. `hKM : ∀ J, IsIwasawaCompact ((low J).p (low J).bot) (KM J)` (Iwasawa coverage of the inverse
   image of `K` in every standard Levi factor, for its minimal parabolic);
6. `vol` with `fam.IsTruncationHaarWeight hK vol`;
7. `T₀ : V fam.T` such that for every proper nonempty standard index `J` there are compact
   factors `CM` of `low J` and weights `volM` with `IsRationalCovering CM`,
   `(low J).IsTruncationHaarWeight (hKM J) volM` and
   `(low J).TruncationEstimateAtStatement (hKM J) CM (fam.intrinsicLeviTruncationParameter J T₀)
   volM` (Theorem 7.1 for \(M_J\) at the lower cutoff \(T_{0,M_Q}\): the induction hypothesis);
8. a standard index `P` and \(\varphi\) with `IsSquareIntegrableInducedForm K hK.isCompact rho
   hsmooth hcalc (fam.p P) (fam.iU P) (fam.l P) φ`, and `hKP : IsIwasawaCompact (fam.p P) K`;
9. a root presentation `r` of `fam.p P` with its Levi and split component in the family, whose
   maximal split torus is a subgroup (`Mono`), whose relative Weyl group is finite (`Fintype`)
   and whose split component maps injectively to that torus (`Mono`), together with `hA`, `hT`:
   the split component of `fam.p P` and the torus of `r` are split tori;
10. `E : ComplexCharacterParameter F (fam.P P) → G(𝔸) → ℂ` and a set `DE` of parameters such that
    `DE` contains every imaginary parameter, every \(\lambda\mapsto E(\lambda)(g)\) is meromorphic
    in coordinates with domain `DE`, and there is \(R\) with \(E(\lambda)=E(\varphi,\lambda)\)
    (`hKP.eisensteinSeries φ λ`) for every `r`-regular \(\lambda\) beyond \(R\);
11. real-linear isomorphisms `eI : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P P)` and
    `eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)`;
12. `Φ : G(𝔸) → ℂ` and `ψΦ : Idx → G(𝔸) → ℂ` with
    `IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ` and
    `fam.IsWeakConstantTerm hsmooth Kinf rho J Φ (ψΦ J)` for every proper nonempty `J`
    (\(\psi_\Phi(J)=\Phi^w_{P_J}\)).

Then there are `ψ : Idx → (Fin n → ℝ) → G(𝔸) → ℂ`, a set `U` of parameters and a real number
`Rl` such that `U` is open and dense in \(\mathbb R^n\), `ψ J x` is a weak constant term of
\(E(i\,\mathrm{eI}(x))\) along \(P_J\) for every proper nonempty `J` and every `x`, and the
following holds. Let \(R_0\ge\) `Rl` with \(\alpha(T_0)\le R_0\) for every simple relative root
\(\alpha\), let \(W\subseteq U\) be any subset, and let `u : (Fin n → ℝ) → QG → ℂ`,
`v : QG → ℂ` and `data : (Fin n → ℝ) → ∀ I, fam.UnitaryPairingExpansion I` be such that

- `u x` (for every `x`) and `v` are measurable;
- (c) for every \(x\in W\),
  `fam.IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK 1 (E (imaginaryParameter F (fam.P P)
  (eI x))) Φ (data x)`;
- (d) `(data x I).IsRegular` for every \(x\in W\) and every standard index `I`;
- (e) *orthogonality of the sliced remainders*: for every proper nonempty `J`, every \(x\in W\),
  every `I ≤ J`, every weak constant term `EI` of \(E(i\,\mathrm{eI}(x))\) along \(P_I\), every
  finite-twist decomposition \((s,\varphi_I)\) of `EI` (`fam.IsSquareIntegrableTwistDecomposition
  rho hsmooth hcalc hKI EI s φI`, `hKI = fam.isIwasawaCompact_index hK I`) and all
  `y : fam.relativeSimpleRoots J → ℝ`, `k ∈ K`, the function
  `fam.normalizedRelativeLeviSlice y k (EI - ∑ λ ∈ s, hKI.parameterTwist (φI λ) λ)` satisfies
  `(low J).IsSquareIntegrableOrthogonal (KM J) … (rhoM J) (hsM J) (hcM J)` along
  `fam.intrinsicStandardIndex J I hI` (the omitted argument is the compactness of `KM J` given by
  Iwasawa coverage for the parabolic of that index): with `y` and `k` fixed, the pairing of the
  slice with every square-integrable inducing form of that index of `low J`, at every positive
  split point, is integrable on `KM J` times the norm-one rational quotient of the Levi of that
  index, for the product of the Haar probability measure of `KM J` and the quotient Haar measure,
  with integral zero;
- (m) *the minimal shell*: for every \(\delta>0\) and every bounded \(B_0\subseteq W\),
  `fam.HasWeakShellRemainderData hK C eT fam.bot T₀ R₀ vol u v data δ B₀`;
- (g) *pointwise bounds on the other proper shells*: for every \(\delta>0\), every bounded
  \(B_0\subseteq W\) and every proper nonempty `J` there are \(M_b>0\), \(\varepsilon_b>0\) and
  \(p\in\mathbb N\) such that for every \(x\in B_0\), all `t`, `s` in `fam.truncationSector eT δ`
  with `T = eT.symm t` regular above \(R_0\) and \(\lVert s\rVert\le\lVert t\rVert\), and every
  `g` in `fam.characteristicShellPoints J hK C T₀ T (eT.symm s)`,
  \[
  \lvert u_x[g]\rvert,\ \lvert v[g]\rvert\le w(g)\,M_b(1+\lVert t\rVert)^p,\qquad
  \lvert u_x[g]-\psi_{J,x}(g)\rvert,\ \lvert v[g]-\psi_\Phi(J)(g)\rvert
    \le w(g)\,M_b e^{-\varepsilon_b\lVert t\rVert}.
  \]

Then
`fam.HasProperShellDifferenceBounds hK C eT T₀ R₀ vol (fun x q => u x q * star (v q)) data W`.
For `W = U` this is the bound on all of `U`; a smaller `W`, for instance the intersection of `U`
with a parameter region on which the data are known to have the properties (c)–(g), needs the
hypotheses only there. The theorem `properShellDifferenceBoundsOfEisenstein` proves
`ProperShellDifferenceBoundsOfEisensteinStatement fam hK C rho hsmooth hcalc`.

`ψ`, `U` and `Rl` are chosen before \(R_0\), `W`, `u`, `v` and `data`; they depend on \(\varphi\),
`E`, \(\Phi\), `ψΦ`, `eI`, `eT` and \(T_0\). The statement says nothing about `ψ J` for `J = fam.top`
or `J = fam.bot`, and nothing about `ψΦ J` for these indices. It does not assert that functions
`u`, `v` or data with the hypotheses exist, and it does not require `u x` and `v` to be the
restrictions of \(E(i\,\mathrm{eI}(x))\) and \(\Phi\) to \(G(\mathbb A)^1\): hypotheses (m) and
(g) are the only relations between `u`, `v` and the weak constant terms. The labels (c), (d),
(e), (g) are those of the page of `Langlands.Global.AdelicWeakShellEisensteinRemainder`; here
(c), (d), (e) are assumed on all of `W` rather than on a bounded subset, (d) for every standard
index, and (e), (g) for every proper nonempty `J`.

*Relation to the source.* In Delorme's proof `u x` and `v` are \(E(\lambda)\) and \(\Phi\) at
\(\lambda=i\,\mathrm{eI}(x)\), and `ψ J x`, `ψΦ J` are their weak constant terms along
\(Q=P_J\). The bounds (g) stand for (7.17), (7.18) (journal p. 27) and for the polynomial bounds
of the tempered estimate for \(\Phi\) and of the uniform estimate for Eisenstein series (cf.
Proposition 4.1), with the weight \(w(g)\) in place of \(e^{\rho(X)}\) and without the central
variable \(Z\); the page of `Langlands.Global.AdelicWeakShellEisensteinRemainder` explains this
correspondence. For the minimal parabolic \(Q=P_0\) Delorme uses the same argument, where the
induction hypothesis for \(M_0\) is the case \(\dim\mathfrak a_0^{M_0}=0\) of Theorem 7.1 ("The
statement is clear for \(\dim\mathfrak a_0^G=0\)", journal p. 26); this module keeps the
corresponding weak remainder data (m) as a hypothesis. The set `U` is an intersection of sets
produced by `weakShellLeviModelOfEisenstein` (module
`Langlands.Global.AdelicWeakShellEisensteinModel`): it is open and dense, and the statement does
not relate it to Delorme's set \(H_c\) otherwise. Hypothesis (e) is not stated separately by
Delorme. The conclusion is the Library's form, without the central variable \(Z\), of the bounds
for \(I_Q(T,\lambda)-J_Q(T,\lambda)\), \(Q\) proper, that Delorme obtains from (7.22), (7.23) and
the induction hypothesis (journal pp. 28–29), with \(J_Q(T,\lambda)\) expressed as a sum over the
standard parabolics \(P_1\subseteq Q\). Delorme's \(I_Q(T,\lambda)\) is an integral over the shell
\(\mathcal C^Q_{T+S,T}\subseteq[G]\) of (7.13) (journal p. 26). He identifies the shell in
\(Q(F)\backslash G(\mathbb A)^1\) with its image in \([G]\) by (7.6) (journal p. 24, for
sufficiently regular \(T\)) and integrates there with (7.7). The Lean conclusion is instead about
`presentedCharacteristicShellIntegral`, the integral over the lifted shell in
\(P_Q(F)\backslash G(\mathbb A)^1\). The Library identifies the two integrals by
`measurePreserving_presentedCharacteristicShellProjection` (module
`Langlands.Global.AdelicCharacteristicShellMeasure`). That theorem assumes
`C.compactSubgroup = K` and `IsRationalCovering C`, and gives a threshold \(R\) depending on `T₀`
such that the projection is measure preserving between the two shells whenever every simple
relative root is at least \(R\) at the cutoff; this is the Library's counterpart of (7.6). This
module does not apply it. The identification is used later, when the shell integrals are summed
to the integral over the characteristic region (`characteristicRegularizedIncrement`, module
`Langlands.Global.AdelicCharacteristicRegularizedIncrement`, which is applied by
`comparableIncrements_of_properShellBounds`). The module proves no analytic fact about Eisenstein
series beyond the Library theorems it applies and its Lean hypotheses.

## The proof

- *Auxiliary data for one shell.* `weakShellRemainderDataOfEisenstein` takes, besides the
  hypotheses above, three further pieces of data for the index `J`; the private lemmas of this
  module construct them.
  - `propEis_exists_haarScalars`: for every `I ≤ J`, the isomorphism
    `normOnePointsIso (fam.intrinsicNestedLeviIso J I hI)` of norm-one points carries the Haar
    measure of the Levi factor of `fam.intrinsicStandardIndex J I hI` to a multiple `sc I` of the
    Haar measure of the norm-one points of \(M_I\). The image of a Haar measure under a
    topological group isomorphism is a regular Haar measure
    (`ContinuousMulEquiv.isHaarMeasure_map`, `Measure.Regular.map`), so
    `Measure.isMulLeftInvariant_eq_smul_of_regular` identifies it with
    `haarScalarFactor` times the given Haar measure; `sc I` is this factor (and `0` for `I` not
    below `J`).
  - `propEis_exists_lowerCoordinates`: for every index `L` of `low J`, the real and complex
    coordinates `ImaginaryAxis.realCoordinates` and `ImaginaryAxis.complexCoordinates` (module
    `Langlands.Global.ImaginaryAxisCoordinates`) of the parameter spaces of \(P^{M_J}_L\), whose
    real tensor of rational characters is finite-dimensional because the character group of a
    parabolic of a connected reductive group is finitely generated; by
    `ImaginaryAxis.complexCoordinates_imaginarySlice` they satisfy
    `ecL L (fun i => z i * I) = imaginaryParameter (eL L z)`.
  - `propEis_exists_dualCoordinates`: real coordinates of the real character dual of the top
    parabolic of `low J`, the composite of `realCharacterDualEquivParameterDual` with the
    coordinate isomorphism of the dual basis of a finite basis of its real parameters.
- *The proper nonempty shells.* For every proper nonempty `J`, take `CM`, `volM` and the
  truncation estimate from hypothesis 7 and the data above, and apply
  `weakShellRemainderDataOfEisenstein` (with hypotheses 1–4, `hKM J`, 6, 8–12 and `ψΦ J`). It
  gives `ψ J`, an open dense set `Good J`, a threshold `Rl J`, the weak constant term property of
  `ψ J x` for every `x`, and the implication: for \(R_0\ge\) `Rl J` with
  \(\alpha(T_0)\le R_0\), \(\delta>0\), bounded \(B_0\subseteq\) `Good J`, and `u`, `v`, `data`
  satisfying (c), (d) for `I ≤ J`, (e) for `J` and (g) for `J` on \(B_0\),
  `fam.HasWeakShellRemainderData hK C eT J T₀ R₀ vol u v data δ B₀`. These witnesses are chosen
  for all `J` at once (`choose!`), with arbitrary values for the other indices.
- *The witnesses.* The standard indices form a finite type (subsets of the finite set of simple
  relative roots). `U` is the intersection of the sets `Good J` over the proper nonempty `J`; it
  is open as a finite intersection of open sets and dense by `dense_iInter_of_isOpen` (a
  countable intersection of open dense sets in the Baire space \(\mathbb R^n\) is dense).
  `Rl` is \(\sum_J\lvert\mathrm{Rl}\,J\rvert\) over all standard indices, so `Rl J ≤ Rl` for every
  `J`. The weak constant term property of `ψ J x` comes from the previous step.
- *Conclusion.* Let \(R_0\), `W`, `u`, `v`, `data` be as in the statement.
  `properShellRemainderBounds` with `IsRationalCovering C` and the measurability of `u x`, `v`
  reduces `HasProperShellDifferenceBounds` on `W` to `HasWeakShellRemainderData` for every
  \(\delta>0\), bounded \(B_0\subseteq W\) and proper `Q`. If `Q` is nonempty, \(B_0\) lies in
  \(W\subseteq U\subseteq\) `Good Q`, \(R_0\ge\) `Rl Q`, and the hypotheses (c), (d), (e), (g) restrict to those of the
  previous step, which gives the data. If `Q` is empty, then `Q = fam.bot` and hypothesis (m)
  gives the data.

## Source

P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107,
[doi:10.1016/j.aim.2023.109107](https://doi.org/10.1016/j.aim.2023.109107): Definition 3.7
(journal p. 13); the pairings \(p_P\) (journal p. 15); (4.3) (journal p. 16); (7.1) (journal
p. 22); \(T_{0,M_Q}\) (journal p. 23); Theorem 7.1 (journal pp. 25–26) and the base case of its
induction (journal p. 26); Lemma 7.2 and (7.13) (journal p. 26); (7.17), (7.18), (7.20) and the
integrals \(I_Q\), \(I^w_Q\) (journal p. 27); (7.21), (7.22), (7.23) (journal p. 28); the
induction hypothesis for \(M_Q\) and \(J_Q(T,\lambda)^Z\) (journal pp. 28–29); the remark before
Lemma 7.10 (journal p. 33). The choice of the open dense parameter set as an intersection over
the proper shells and the construction of the Haar scalars and coordinates are derived content
of this module.
