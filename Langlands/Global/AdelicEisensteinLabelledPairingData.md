# Labelled weak pairing data of an Eisenstein series

In the proof of Theorem 7.1 of P. Delorme, *On the spectral theorem of Langlands*, Advances in
Mathematics **426** (2023), 109107 (journal pp. 25–26), the regularized pairing
\[
\omega^T_{P_0}(E(\lambda),\Phi)^Z=\sum_{Q\in\mathcal P_{st}}r^T_Q\bigl(E(\lambda)^w_Q,\Phi^w_Q\bigr)^Z
\]
is computed from the weak constant terms \(E(\lambda)^w_Q\) and \(\Phi^w_Q\) (Definition 3.7,
journal p. 13). By (7.12) (journal p. 25), each summand is a finite sum over the exponents
\(\mu\in\mathcal E_Q(\Phi)\) of \(\Phi^w_Q\) and over the exponents \(s\lambda\) of
\(E(\lambda)^w_Q\), \(s\in W(P|Q)\), of terms whose denominators are the products
\(\theta_Q(s\lambda-\mu)\) of coroot values. Delorme reads off from (7.12) that these summands are
analytic outside a finite union of hyperplanes (Theorem 7.1 (i)), and Lemma 7.6 (journal p. 32)
shows that the regularized pairing tested against a smooth compactly supported function on the
generic set tends to zero along the sectors \(d_{P_0}(T)\ge\delta\lVert T\rVert\) (journal p. 31).

The module `Langlands.Global.AdelicEisensteinLabelledPairingData` proves this structure for the
Library's formulation: it produces fixed affine labels \(\lambda\mapsto s\lambda-\mu\), the unitary
pairing data of the weak constant terms at every imaginary parameter, a holomorphic extension
`f T` of the regularized pairing with local hyperplane presentations on an open dense domain, and
the tested decay of `f`. These are, in this order, the label, generic-domain, pairing-expansion,
holomorphy and part of the tested-limit inputs of `TruncationAnalyticAssemblyStatement` (module
`Langlands.Global.AdelicTruncationAnalyticAssembly`). The inducing part of the weak constant terms
of the Eisenstein series (Delorme's (4.3) together with (4.6)) is a hypothesis of the statement,
in the form `OnAxisEqualLeviEisensteinInducingPartStatement` of the module
`Langlands.Global.AdelicOnAxisEqualLeviInducingPart`.

## Notation

The family `fam : StandardParabolicFamily F G` fixes a number field \(F\), an affine group scheme
\(G\) of finite type over \(F\), its standard parabolic subgroups \(P_Q=\) `fam.P Q` with standard
Levi subgroups \(M_Q=\) `fam.M Q` (inclusions `fam.l Q`, `fam.p Q`), the maximal split torus
\(T\) with real cocharacter space `V fam.T` \(=\mathfrak a_0\), and the simple relative roots
\(\Delta_0\). `Idx` is `StandardIndex F G fam.i fam.ν`, the standard indices (subsets of
\(\Delta_0\)); `fam.top` is \(G\) itself. For an index \(Q\), \(\Delta_Q=\) `fam.relativeSimpleRoots
Q` is the set of simple roots outside `Q.1`, `fam.relativeCoroot Q α` \(=\check\alpha_Q\) and
`fam.corootValue Q λ α` \(=\langle\lambda,\check\alpha_Q\rangle\) for \(\lambda\in\mathfrak
a^*_{Q,\mathbb C}=\) `ComplexCharacterParameter F (fam.P Q)`. `imaginarySlice x` is
\((ix_1,\dots,ix_n)\in\mathbb C^n\) for \(x\in\mathbb R^n\), and `imaginaryParameter` sends a real
parameter \(y\) to \(iy\).

The following Library notions enter the conclusion (module
`Langlands.Global.AdelicTruncatedEisensteinPairing` unless stated otherwise).

- `AffineExponentLabels P Q`: finitely many maps \(\lambda\mapsto A_k\lambda+b_k\) from
  \(\mathfrak a^*_{P,\mathbb C}\) to \(\mathfrak a^*_{Q,\mathbb C}\), \(A_k\) complex linear;
  `L.label k λ` is \(A_k\lambda+b_k\).
- `genericParameterRegion P L`: the \(\lambda\) with
  \(\langle A_k\lambda+b_k,\check\alpha_Q\rangle\ne0\) for every \(Q\), every label \(k\) of
  `L Q` and every \(\alpha\in\Delta_Q\).
- `UnitaryPairingExpansion Q`: a finite set of exponents \(\lambda\) with real part \(0\) and a
  polynomial in the coroot coordinates for each, describing
  \(X\mapsto\sum_\lambda e^{\langle\lambda,X\rangle}P_\lambda(c)\) on
  \(X=\sum_{\alpha\in\Delta_Q}c_\alpha\check\alpha_Q\). `e.IsLabelledBy (L Q) λ` says that every
  exponent of `e` is a label of `L Q` at \(\lambda\).
- `IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK z E Φ e`: for every \(Q\) there are
  weak constant terms \(E_Q\) of \(E\) and \(\Phi_Q\) of \(\Phi\) along \(Q\) (`IsWeakConstantTerm`
  for the archimedean part of \(K\)) and a finite decomposition
  \(E_Q=\sum_{\lambda\in s}(\varphi_\lambda)_\lambda+f_1\) (`IsSquareIntegrableTwistDecomposition`)
  with square-integrable induced \(\varphi_\lambda\) and a remainder \(f_1\) satisfying
  `IsSquareIntegrableOrthogonal`: at every point of the positive split component of \(P_Q\), the
  pairing of \(f_1\) against every square-integrable induced test is integrable with integral
  \(0\), on \(K\times M_Q(F)\backslash M_Q(\mathbb A)^1\) with Haar probability measure times
  quotient Haar measure, the integrand being evaluated at the chosen representative `Quotient.out`
  of each coset. Moreover (`IsNormalizedPairingExpansion`), for every point \(a\) of the positive
  split component of \(P_Q\) and every \(c\in\mathbb R^{\Delta_Q}\) with
  \(H_Q(a)=\) `characterLog F (fam.P Q) a` \(=\sum_{\alpha\in\Delta_Q}c_\alpha\check\alpha_Q\), the
  pairing integrand at \(a\) of the central translate by \(z\) of each \((\varphi_\lambda)_\lambda\),
  \(\lambda\in s\), against the central translate by \(z\) of \(\Phi_Q\) is integrable, and
  `e Q` evaluated at \(c\) equals the sum over \(\lambda\in s\) of these normalized pairings (3.7)
  (journal p. 15). Points \(a\) whose \(H_Q(a)\) lies outside the real span of the coroots
  \(\check\alpha_Q\) impose no condition. Item 3 below uses \(z=1\).
- `regularizedPairing vol e T` \(=\sum_Q\mathrm{vol}(Q)\cdot\) `(e Q).regularizedConeIntegral T`,
  where the regularized cone integral of `e Q` is
  \(\sum_\lambda e^{\langle\lambda,T_Q\rangle}R(\langle\lambda,\check\alpha_Q\rangle_\alpha,
  P_\lambda(\varpi(T)+\cdot))\) with \(T_Q=\sum_\alpha\varpi_\alpha(T)\check\alpha_Q\)
  (`weightCoordinate`) and the regularized integral over the negative orthant
  \(R(z,P)=\sum_kP_k\prod_\alpha(-1)^{k_\alpha}k_\alpha!\,z_\alpha^{-k_\alpha-1}\)
  (`negativeOrthantRegularizedIntegral`). With `vol Q` \(=C_Q\) it is Delorme's
  \(\omega^T_{P_0}\) of Theorem 7.1.
- `HasImaginaryHyperplanePresentation f D` (module
  `Langlands.Global.AdelicTruncationRegularization`): at every point \(s_0\) of the imaginary
  slice there are finitely many complex linear forms \(\ell_k\), real on real vectors and not
  identically zero there, an open \(W\ni s_0\) and \(h\) holomorphic on \(W\) with
  \(h=\prod_k\ell_k(\cdot-s_0)\,f\) on \(W\cap D\).
- `truncationSector eT δ` (module `Langlands.Global.AdelicTruncationSectorGeometry`): the
  \(t\in\mathbb R^m\) with \(\mathrm{eT}^{-1}t\) in the real span of the coroots and
  \(\delta\lVert t\rVert\le\alpha(\mathrm{eT}^{-1}t)\) for every \(\alpha\in\Delta_0\).

## The statement

`EisensteinLabelledPairingDataStatement fam` assumes `OnAxisEqualLeviEisensteinInducingPartStatement`
and then quantifies over:

- a subgroup \(K\) of \(G(\mathbb A)\) with `IsIwasawaCompact (fam.p fam.bot) K`
  (compact, \(P_0(\mathbb A)K=G(\mathbb A)\)), `IsMaximalCompactSubgroup F G K`, maximal compact
  pullbacks of \(K\) to every standard Levi \(M_Q\), and `IsPositiveTorusCompatible` for
  `fam.T`;
- a closed matrix embedding `rho : MatrixRepresentation G (Fin N)` (`IsClosedSubgroup rho`) with
  \(0<N\), smoothness `hsmooth : SmoothOfRelativeDimension d G.X.hom` and
  `hcalc : AdelicDifferentialCommutator F G hsmooth`;
- real numbers `vol Q` for the standard indices;
- a standard index \(P\ne G\) (`P ≠ fam.top`), a function \(\varphi\) on \(G(\mathbb A)\) with
  `IsSquareIntegrableInducedForm` for \(P\) (an element of \(\mathcal A^2_P(G)\)), and a function
  \(\Phi\) with `IsLogSquareIntegrableAutomorphicForm` (Delorme's Theorem 7.1 takes
  \(\Phi\in\mathcal A^{temp}(G)\); the Lean hypothesis is the one used by the Library's theorems on
  weak constant terms of \(\Phi\));
- a root presentation `r` of \(P\) with its `Mono`, `Fintype` and `Mono` instances and split tori
  `hA`, `hT`;
- a function `E` from \(\mathfrak a^*_{P,\mathbb C}\) to functions on \(G(\mathbb A)\) and a set
  `DE` containing the imaginary axis, such that for every \(g\) the scalar evaluation
  \(\lambda\mapsto E(\lambda)(g)\) satisfies `IsMeromorphicInCoordinatesOn` with `DE`: in every
  complex linear chart of the finite-dimensional parameter space it is meromorphic on the entire
  parameter space with domain of holomorphy the preimage of `DE`, which is open and dense. In
  particular each scalar evaluation is holomorphic at every imaginary parameter. Moreover `E`
  agrees with the Eisenstein series `eisensteinSeries φ` of \(\varphi\) on the regular parameters
  of `r` beyond some \(R\);
- linear charts `ec : (Fin n → ℂ) ≃ₗ[ℂ]` \(\mathfrak a^*_{P,\mathbb C}\) and
  `eI : (Fin n → ℝ) ≃ₗ[ℝ]` \(\mathfrak a^*_P\) with `ec (imaginarySlice x) = imaginaryParameter
  (eI x)` for every \(x\), and a linear chart `eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)`.

Write \(\Lambda(x)=\) `ec (imaginarySlice x)` \(\in i\mathfrak a^*_P\) and
\(U=\{x:\Lambda(x)\in\) `genericParameterRegion P L`\(\}\). The conclusion is that there are labels
`L Q : AffineExponentLabels P Q`, pairing data `e₀ x Q : UnitaryPairingExpansion Q` for every
\(x\in\mathbb R^n\), a set \(D\subseteq\mathbb C^n\) and functions `f T : (Fin n → ℂ) → ℂ` for
\(T\in\mathfrak a_0\) such that

1. for every \(Q\), label \(k\) and \(\alpha\in\Delta_Q\) there is \(x\in\mathbb R^n\) with
   \(\langle\text{`(L Q).label k`}(\Lambda(x)),\check\alpha_Q\rangle\ne0\);
2. \(D\) is open and dense, and `imaginarySlice ⁻¹' D` \(=U\);
3. for every \(x\in\mathbb R^n\) (not only \(x\in U\)),
   `IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK 1 (E (Λ x)) Φ (e₀ x)` holds and every
   `e₀ x Q` is labelled by `L Q` at \(\Lambda(x)\);
4. for every \(T\), `f T` is complex differentiable on \(D\), has
   `HasImaginaryHyperplanePresentation (f T) D`, and
   `f T (imaginarySlice x) = regularizedPairing vol (e₀ x) T` for every \(x\in\mathbb R^n\);
5. for every \(\delta>0\) and every smooth (`ContDiff ℝ ∞`) compactly supported
   \(\beta:\mathbb R^n\to\mathbb R\) with topological support in \(U\),
   \[
   \int_{\mathbb R^n}\beta(x)\,f\bigl(\mathrm{eT}^{-1}t,\ ix\bigr)\,dx\longrightarrow0
   \]
   (Lebesgue measure on `Fin n → ℝ`) as \(\lVert t\rVert\to\infty\) with \(t\) in
   `fam.truncationSector eT δ`, that is along
   `comap (fun t => ‖t‖) atTop ⊓ 𝓟 (fam.truncationSector eT δ)` (sup norm on \(\mathbb R^m\)).

At a point \(x\notin U\) some coroot value of some label vanishes, and the identity in item 4 is an
identity between two instances of the same closed formula, in which \(z^{-1}\) is evaluated with
Lean's convention \(0^{-1}=0\); `TruncationAnalyticAssemblyStatement` uses items 3 and 4 only at
points of \(U\). Item 5 is the limit of Delorme's Lemma 7.6 (journal p. 32) for the regularized
pairing at the unit central translate, for tests supported where all displayed coroot
denominators are nonzero. The limit of the tested truncated pairing for tests supported off the
finite support \(S\) of Delorme's distribution \(T_{\Phi,Z}\) (Lemma 7.4, journal pp. 31–32) is
Lemma 7.5 (journal p. 32), and Lemma 7.7 combines the two limits; neither is part of this
statement.

`eisensteinLabelledPairingData` proves the statement. The labels are
\(\lambda\mapsto A_{Q,i}\lambda-\mu_{Q,j}\), where \(A_{Q,i}\) are the Weyl maps of the inducing
data and \(\mu_{Q,j}=i\,y_{Q,j}\) are the imaginary exponents of the unitary components of the
weak constant term of \(\Phi\) along \(Q\): Delorme's labels \(s\lambda-\mu\) of (7.12).

## The proof

1. **Inducing part.** The hypothesis `OnAxisEqualLeviEisensteinInducingPartStatement`, applied
   with the real chart `eI`, gives for every \(Q\) a finite count, Weyl conjugations
   \(c_{Q,i}:M_Q\to M_P\) at normalizer points whose inverse Weyl class carries `Q.1` onto `P.1`,
   retractions \(\pi_{Q,i}\) of \(M_Q\to P_Q\), square-integrable induced vectors \(v_{Q,i}\) for
   \(Q\), coefficients \(\mathrm{coeff}_{Q,i}\) complex differentiable on an open set
   \(\mathrm{hol}\) containing the imaginary slice, and, at every \(x\), a weak constant term
   \(E_Q(x)\) of \(E(\text{`realChart eI (imaginarySlice x)`})\) along \(Q\) such that
   \(E_Q(x)-\sum_i\mathrm{coeff}_{Q,i}(ix)\,(v_{Q,i})_{A_{Q,i}\Lambda(x)}\) satisfies
   `IsSquareIntegrableOrthogonal`, with \(A_{Q,i}=\) `weylParameter (fam.l P) (c Q i) (π Q i)`.
   The identity `ec (imaginarySlice x) = imaginaryParameter (eI x)` and `realChart_I_mul` give
   `realChart eI (imaginarySlice x)` \(=\Lambda(x)\).
2. **The test form.** For every \(Q\) the form \(\Phi\) has a weak constant term \(\psi_Q\)
   (`logSquareIntegrableWeakConstantTermExistence_of_automorphy`, with ordinary constant-term
   automorphy from `constantTermAutomorphy` and the exponent decomposition
   `adelicNormalizedExponentDecompositionReduction parabolicHarishChandraFiniteness`).
   `weakConstantTermUnitaryComponents` (with `weakConstantTermComponentPairingIntegrable`) writes
   \(\psi_Q=\sum_jw_{Q,j}\) with injective real frequencies \(y_{Q,j}\), `HasExponent` of
   \(w_{Q,j}\) equal to \(iy_{Q,j}\), and integrable pairings of every \(w_{Q,j}\) with every
   square-integrable induced form for \(Q\) at every point of the positive split component.
3. **Fixed labels.** For every \(Q\), `weakPairingFiniteAssembly P Q` with the linear maps
   \(A_{Q,i}\), the coefficients \(\lambda\mapsto\mathrm{coeff}_{Q,i}(\mathrm{ec}^{-1}\lambda)\), the
   vectors \(v_{Q,i}\), the exponents \(\mu_{Q,j}=iy_{Q,j}\), the components \(w_{Q,j}\) and the
   family \(\lambda\mapsto E_Q(\operatorname{Im}\mathrm{ec}^{-1}\lambda)\) gives labels `L Q`
   whose members are exactly the pairs \((A_{Q,i},-\mu_{Q,j})\), polynomials \(p_{Q,i,j}\), and,
   at every \(\lambda\) with \(\operatorname{Re}A_{Q,i}\lambda=0\) for all \(i\) where the
   orthogonality of step 1 holds, a twist decomposition, a normalized pairing expansion against
   \(\sum_jw_{Q,j}=\psi_Q\), the labelling, and the identity
   \[
   \text{regularized cone integral of the data at }T=\sum_{i,j}\mathrm{coeff}_{Q,i}\,
   e^{\langle A_{Q,i}\lambda-\mu_{Q,j},T_Q\rangle}
   R\bigl(\langle A_{Q,i}\lambda-\mu_{Q,j},\check\alpha_Q\rangle_\alpha,\ p_{Q,i,j}(\varpi(T)+\cdot)\bigr).
   \]
4. **Pairing data at every imaginary point.** At \(\lambda=\Lambda(x)\) the real parts vanish
   (`weylParameter_imaginaryParameter`, `parameterRealPart_imaginaryParameter`), and
   \(\operatorname{Im}\mathrm{ec}^{-1}\Lambda(x)=x\), so step 1 supplies the orthogonality. The
   resulting data are `e₀ x Q`. The central translate by \(1\) is the identity, so the normalized
   pairing expansion of step 3 against \(\psi_Q\) is the one required by
   `IsWeakConstantTermPairingExpansion` at \(z=1\); this proves item 3.
5. **The affine sum.** Index the triples \(u=(Q,i,j)\) by a sigma type. Put
   \(\mathrm{lin}_{u,\alpha}(s)=\langle A_{Q,i}\,\mathrm{ec}(s),\check\alpha_Q\rangle\) and
   \(b_{u,\alpha}=-\langle iy_{Q,j},\check\alpha_Q\rangle\), so
   \(\mathrm{lin}_{u,\alpha}(s)+b_{u,\alpha}=\langle A_{Q,i}\mathrm{ec}(s)-\mu_{Q,j},
   \check\alpha_Q\rangle\). Let \(W=\mathrm{hol}\cup(\overline{\mathrm{hol}})^c\), an open dense set
   containing the imaginary slice, and let the coefficient of \(u\) be
   \(\mathrm{vol}(Q)\,\mathrm{coeff}_{Q,i}\) on \(\mathrm{hol}\) and \(0\) on its complement; it is
   complex differentiable on \(W\). Put
   \(D=W\cap\{s:\mathrm{lin}_{u,\alpha}(s)+b_{u,\alpha}\ne0\text{ for all }u,\alpha\}\) and let
   `f T` be `affineRegularizedSum` of these affine forms, coefficients, the weights
   \(\varpi_\alpha(T)\) relative to \(Q\) and the polynomials \(p_{Q,i,j}\). Because the labels are
   exactly the pairs \((A_{Q,i},-\mu_{Q,j})\), the second set is
   \(\mathrm{ec}^{-1}(\)`genericParameterRegion P L`\()\).
6. **Labels, domain.** Each label is some \((A_{Q,i},-\mu_{Q,j})\), and \(c_{Q,i}\) is an
   isomorphism (`IsWeylConjugation.isIso`), so `exists_imaginary_weylCoroot_ne_zero` gives item 1.
   `open_dense_genericParameterRegion` makes \(\mathrm{ec}^{-1}\)(generic region) open and dense;
   the intersection with the open dense \(W\) is open and dense, and since the imaginary slice lies
   in \(W\), `imaginarySlice ⁻¹' D` \(=U\). This is item 2.
7. **Holomorphy and presentation.** `affineRegularizedSumPresentation` with the open set \(W\)
   applies: the coefficients are differentiable on \(W\); \(\mathrm{lin}_{u,\alpha}\) is real on
   real vectors, since on \(x\in\mathbb R^n\) it equals the real pairing of
   `realWeylParameter (eI x)` with \(\check\alpha_Q\); and every affine form is nonzero somewhere on
   the imaginary slice (`exists_imaginary_weylCoroot_ne_zero`). This gives the first two parts of
   item 4.
8. **Values on the imaginary slice.** On the imaginary slice the coefficient of \(u\) is
   \(\mathrm{vol}(Q)\,\mathrm{coeff}_{Q,i}(ix)\). Splitting the sum over triples as
   \(\sum_Q\sum_{i,j}\) and inserting the identity of step 3 at \(\lambda=\Lambda(x)\) gives
   \(\sum_Q\mathrm{vol}(Q)\cdot\)(regularized cone integral of `e₀ x Q`), which is
   `regularizedPairing vol (e₀ x) T` (the finite sum over the finitely many standard indices).
9. **Tested decay.** `sectorRegularizedTestedDecay` (module
   `Langlands.Global.AdelicSectorRegularizedTestedDecay`) with the indices \(u\mapsto Q\), the set
   \(W\) and \(U_0=U\) gives item 5. Its hypotheses are checked as follows: the coefficients are
   differentiable on \(W\); \(\mathrm{lin}_{u,\alpha}\) is real on real vectors (step 7);
   \(b_{u,\alpha}=-i\langle y_{Q,j},\check\alpha_Q\rangle\) is purely imaginary
   (`labelled_pairing_imaginary`); \(\Delta_Q\) is nonempty for every triple, because a triple
   with \(Q=G\) would give a Weyl class carrying all of \(\Delta_0\) onto `P.1`, so `P.1` would have
   the cardinality of \(\Delta_0\) and \(P=G\), against \(P\ne G\); a real point with
   \(\operatorname{Re}\mathrm{lin}_{u,\alpha}>0\) for all \(\alpha\) is
   `eI.symm (σ.symm (∑ β, y β))`, where \(\sigma\) is the real linear equivalence
   `realWeylParameter (c Q i) (π Q i)` (`IsWeylConjugation.exists_realWeylParameter_linearEquiv`,
   with a retraction of \(P\) from `exists_unipotentRadical_retraction`) and \(y_\beta\) are the
   vectors dual to the coroots \(\check\beta_Q\) (`relativeCorootDuality`), so that
   \(\mathrm{lin}_{u,\alpha}\) takes the value \(1\) there; and every \(x\in U\) has \(ix\in W\)
   and all affine forms nonzero at \(ix\).

The theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Scope

The statement is conditional on `OnAxisEqualLeviEisensteinInducingPartStatement`; that module
derives it from `EisensteinWeakBruhatConstantTermStatement`,
`IntertwiningSquareIntegrableExpansionStatement` and the on-axis proper-target orthogonality
(Delorme's (4.6)), and this module does not prove those statements. Item 5 concerns the regularized
pairing only (Lemma 7.6). The limit of the tested truncated pairing for tests supported off \(S\)
(Lemma 7.5) and the combination of the two limits (Lemma 7.7) are outside this module.

## Source

P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics **426** (2023),
109107: Definition 3.7 (weak constant term) on journal p. 13; the normalized pairing (3.7) and the
decomposition before Remark 3.9 on journal p. 15; (4.3) on journal pp. 16–17 and (4.6) on journal
pp. 17–18; (7.8)–(7.12) and Theorem 7.1 on journal pp. 24–26; the sector limit on journal p. 31;
Lemmas 7.5, 7.6 and 7.7 on journal p. 32. The published PDF is `delorme-2023-spectral-theorem-langlands`,
SHA-256 `9b2e82af72ac45c9745357d475153d43d29ec3e1ea68bf51980acf466110e2df`.
