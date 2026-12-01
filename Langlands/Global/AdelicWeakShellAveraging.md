# Averaging lower pairing expansions over the compact subgroup

In the proof of Lemma 7.2 (journal p. 29), Delorme passes from the regularized Levi pairings
\(r^T_{R_1}\bigl(([E(\lambda)^w_Q]_{M_Q,k})^w_{R_1},([\Phi^w_Q]_{M_Q,k})^w_{R_1}\bigr)\) of the
restrictions to \(M_Q\) at \(k\in K\), for the standard parabolic subgroups \(R_1\) of \(M_Q\), to
the exponential polynomials \(p_{P_1}(E(\lambda)^w_{P_1},\Phi^w_{P_1})\) of the standard parabolic
subgroups \(P_1\subset Q\) of \(G\) with \(P_1\cap M_Q=R_1\): "Using Lemma 3.8 (iv), the
definition (7.9), for \(M_Q\) and \(R_1\), and integrating over \(K\), one sees" the formula for
\(J_Q(T,\lambda)^Z\). The ingredients of this step are the following.

- *Normalized restriction* ((3.5), journal p. 14): for a function \(\varphi\) on
  \(G(\mathbb A)\) and \(k\in K\), \(\varphi_{M_Q,k}(m)=e^{-\rho_Q(H_Q(m))}\varphi(mk)\) for
  \(m\in M_Q(\mathbb A)\).
- *Lemma 3.8 (iv)* (journal p. 14, from the second assertion of (3.6)): for \(P_1\subset Q\),
  \(R_1=P_1\cap M_Q\) and \(k\in K\), one has on \(M_{P_1}(\mathbb A)\)
  \[
  (\varphi^w_{P_1})_{M_{P_1},k}=\bigl[\bigl((\varphi^w_Q)_{M_Q,k}\bigr)^w_{R_1}\bigr]_{M_{P_1},1}.
  \]
  The left side is the normalized restriction (3.5) of the weak constant term along \(P_1\). On the
  right, the weak constant term along \(R_1\) of the function \((\varphi^w_Q)_{M_Q,k}\) on
  \(M_Q(\mathbb A)\) is restricted to \(M_{P_1}(\mathbb A)\) and multiplied by
  \(e^{-\rho_{R_1}(H_{P_1}(m))}\): this is the normalized restriction from \(M_Q\) to
  \(M_{P_1}\) at the compact variable \(1\).
- *The pairing \(p_P\)* (journal p. 15, after (3.7)): for \(\varphi\in\mathcal A^2_P(G)\) and
  \(\psi\in\mathcal A^{temp}_P(G)\), \(p_P(\varphi,\psi)(X)=(\varphi,\psi)^X_P\) is the
  exponential polynomial
  \[
  (\varphi,\psi)^X_P=e^{-2\rho_P(X)}\int_{M_P(F)\backslash M_P(\mathbb A)^1\times K}
    \varphi(\exp_P X\,m_1k)\,\overline{\psi(\exp_P X\,m_1k)}\,dm_1\,dk .
  \]
  It is extended to \(\varphi=\varphi_1+\varphi_2\in\mathcal A^{temp,c}_P(G)\oplus\mathcal
  A^2_P(G)\) by \(p_P(\varphi,\psi)=p_P(\varphi_2,\psi)\): only the square-integrable part
  \(\varphi_2\) of the first argument enters. The regularized pairing (7.9) (journal p. 25), and
  with it the pairings \(r^T_{R_1}\) and \(p_{P_1}\) of the step on p. 29, use this extended
  pairing.

This module proves the computation behind that step as a conditional evaluation identity for
*ordinary* pairings of explicitly given functions. With \(Q=P_J\) and \(R_1=L_I\), suppose that the
normalized restrictions of two functions `A` and `g` on \(G(\mathbb A)\) to the norm-one points
of \(M_J(\mathbb A)\), at the split point with coordinates `y` and at `k`, are finite
combinations \(\sum_j\alpha_j(y,k)B_j\) and \(\sum_l\beta_l(y,k)h_l\) of fixed functions on
\(M_J(\mathbb A)\). If the ordinary normalized pairings of `A` and `g` along \(P_I\) are described
by an expansion `dataI`, and the ordinary normalized pairings of `B j` and `h l` along the
parabolic of \(L_I\) in \(M_J\) by expansions `Ei (j, l)`, then the \(K\)-averages of the
coefficient products, weighted by the lower expansions, give `dataI` at the nested coordinates,
times the Haar scale of the Levi identification.

*How the statement is meant to be applied.* To evaluate the extended pairing
\(p_{P_1}(E(\lambda)^w_{P_1},\Phi^w_{P_1})\) with \(P_1=P_I\), the first argument `A` has to be
the square-integrable part of \(E(\lambda)^w_{P_I}\) that the extended pairing retains (a finite
sum of square-integrable forms twisted by unitary characters, with the central translation of
(7.9) applied), and the second argument `g` the tested weak term \(\Phi^w_{P_I}\) with the same
central translation; then hypothesis 1 below is the ordinary pairing expansion of these two
functions. Likewise the lower expansions `Ei (j, l)` describe the extended lower pairings
\(p_{R_1}\) only if the `B j` are the square-integrable parts along \(L_I\) retained by
\(p_{R_1}\) and the `h l` the tested lower weak terms. The finite decompositions of hypotheses 4
and 5 are where \(K\)-finiteness and (3.2) enter: \(K\)-finiteness confines the dependence of the
normalized restrictions on the compact variable `k` to finitely many coefficient functions, and
the finite exponential-polynomial expansion (3.2) (journal p. 10) gives the dependence on the
split coordinate `y` as a finite sum of exponentials times polynomials. Relating, through
Lemma 3.8 (iv), the restrictions of the square-integrable parts along \(P_I\) to the
square-integrable parts along \(L_I\) of the restricted weak terms is a further input. The module
proves none of these identifications: the slice identities and the ordinary pairing expansions
for the given functions are hypotheses of the statement, and the statement applies to arbitrary
functions and data satisfying them.

## Data and notation

- `F` is a number field, `G` an affine group scheme over `Spec F`, locally of finite type, with
  affine structure morphism, and `fam` a standard parabolic family of `G` (its fields give the
  connected reductivity of `G`, the standard parabolics `P_I` with Levi factors `M_I` and the
  relative simple roots and coroots, indexed by the standard indices `Idx`). `J` is a standard
  index and `M = fam.M J`.
- `K` is a subgroup of \(G(\mathbb A)\) with `hK : IsIwasawaCompact (fam.p fam.bot) K` (`K` is
  compact and \(P_0(\mathbb A)K=G(\mathbb A)\)); `dk` is its Haar probability measure
  `compactHaarProbability`.
- `low = fam.intrinsicStandardFamily J` is the standard parabolic family of \(M_J\); `KM` is the
  inverse image of `K` in \(M_J(\mathbb A)\) with a fixed
  `hKM : IsIwasawaCompact ((low).p (low).bot) KM`. For `I ≤ J` (`hI`),
  \(L_I\) = `fam.intrinsicStandardIndex J I hI` is the standard index of `low` with the same simple
  roots, and `fam.intrinsicNestedLeviIso J I hI` identifies the Levi factor of \(L_I\) with
  \(M_I\); `normOnePointsIso` is the induced isomorphism of the groups of norm-one adelic points.
- `X` is the coordinate space `fam.relativeSimpleRoots J → ℝ`, and for a family `f` and an index
  `Q` of `f`, `splitPoint[f, Q, c]` is the relative parabolic split point of \(P_Q\) with coroot
  coordinates `c` (the positive split point whose parabolic logarithm is
  \(\sum_\alpha c_\alpha\check\alpha_Q\), lying in \(G(\mathbb A)^1\)).
- `fam.normalizedRelativeLeviSlice y k f` is the function on \(M_J(\mathbb A)\) whose value at
  `m` is \(f(a_y\,m\,k)\) divided by the half-modulus of \(P_J\) at \(a_y m\), where \(a_y\) is
  the split point of \(P_J\) with coordinates `y`: Delorme's \(f_{M_Q,k}\) of (3.5) evaluated at
  \(a_y m\).
- `fam.squareIntegrablePairingIntegrand K I x f g` is the function
  \((k,q)\mapsto f(x\,\dot q\,k)\overline{g(x\,\dot q\,k)}\) on \(K\times
  M_I(F)\backslash M_I(\mathbb A)^1\), where \(\dot q\) = `Quotient.out q` is the chosen
  representative of `q`; `fam.squareIntegrablePairingMeasure K hKc I` is the product of the Haar
  probability measure of `K` and the quotient Haar measure. `fam.normalizedPairing K hKc I x f g`
  is the inverse square of the half-modulus of \(P_I\) at `x` times the integral of that
  integrand: Delorme's \((f,g)^X_{P_I}\) at \(x=\exp_{P_I}X\). For the slices and for `B j`,
  `h l` the corresponding objects of `low` are used; for functions that are not left invariant
  under the rational points of the Levi factor the values depend on the chosen representatives.
- `UnitaryPairingExpansion I` is a finite set of unitary exponents with polynomial coefficients
  in the coordinates indexed by the simple roots outside `I`; `eval c` is the exponential
  polynomial at the coordinate vector `c`.
- `fam.nestedRelativeSplitAdd hI (y, c')` is the coordinate vector, at the level `I`, of the sum
  of the split vector of `y` for `J` and the split vector of `c'` for \(L_I\) in \(M_J\).

## The statements

**`characterLog_relativeParabolicSplitPoint`.** For every standard index `Q` and every coordinate
vector `c`, the parabolic logarithm `characterLog F (fam.P Q)` of
`fam.relativeParabolicSplitPoint Q ((fam.relativeSplitCoordinatesEquiv Q).symm c)` is
\(\sum_\alpha c_\alpha\,\check\alpha_Q\) (the relative coroots of `Q`).

**`IsNormalizedPairingExpansion.sum_splitPoint`.** If `fam.IsNormalizedPairingExpansion K hKc Q s u g e`
holds (at every positive split point of \(P_Q\) with coroot coordinates `c`, the pairing
integrands of the `u i`, `i ∈ s`, against `g` are integrable and their normalized pairings sum to
`e.eval c`), then at the relative split point with coordinates `c` the pairing integrand of
\(\sum_{i\in s}u_i\) against `g` is integrable and the normalized pairing of \(\sum_{i\in s}u_i\)
with `g` is `e.eval c`. This puts an expansion of that form into the shape of the hypothesis on
`dataI` below.

**`WeakShellAveragingStatement fam J hK hKM`** says: for every `I ≤ J` and every
\(\mathrm{sc}\in\mathbb R_{\ge0}\) such that `normOnePointsIso (fam.intrinsicNestedLeviIso J I hI)`
carries the Haar measure of the norm-one points of the Levi factor of \(L_I\) to `sc` times the
Haar measure of the norm-one points of \(M_I\) (both are the measures `Measure.haar` of these
locally compact groups); for all functions `A g : G(𝔸) → ℂ` that are left invariant under the
rational points of \(M_I\) (\(A(r z)=A(z)\) and \(g(rz)=g(z)\) for \(r\in M_I(F)\)); for every
`dataI : fam.UnitaryPairingExpansion I` such that

1. *ambient expansion*: for every coordinate vector `c` of `I`, the pairing integrand of `A`
   and `g` at `splitPoint[fam, I, c]` is integrable and
   `fam.normalizedPairing K hK.isCompact I splitPoint[fam, I, c] A g = dataI.eval c`;

for all finite types `Iu`, `Iv`, functions `B : Iu → M(𝔸) → ℂ` and `h : Iv → M(𝔸) → ℂ`, and lower
expansions `Ei : Iu × Iv → (low).UnitaryPairingExpansion L_I` such that

2. *lower expansions*: for every pair `p` and every coordinate vector `c'` of \(L_I\), the
   pairing integrand of `B p.1` and `h p.2` at `splitPoint[low, L_I, c']` (for `KM`) is
   integrable and their normalized pairing there is `(Ei p).eval c'`;

and for all coefficients `α : Iu → X → K → ℂ` and `β : Iv → X → K → ℂ` such that

3. *integrable coefficients*: for every `y` and every pair `p`, the function
   \(k\mapsto\alpha_{p_1}(y,k)\overline{\beta_{p_2}(y,k)}\) is integrable for `dk`;
4. *decomposition of `A`*: for all `y`, `k` and every norm-one point `m` of \(M(\mathbb A)\),
   `fam.normalizedRelativeLeviSlice y k A m` \(=\sum_j\alpha_j(y,k)\,B_j(m)\);
5. *decomposition of `g`*: for all `y`, `k` and every norm-one `m`,
   `fam.normalizedRelativeLeviSlice y k g m` \(=\sum_l\beta_l(y,k)\,h_l(m)\);

one has, for every `y : X` and every coordinate vector `c'` of \(L_I\),
\[
\sum_{p\in Iu\times Iv}\Bigl(\int_K\alpha_{p_1}(y,k)\,\overline{\beta_{p_2}(y,k)}\,dk\Bigr)\,
  (Ei\ p)\text{.eval}(c')
  =\mathrm{sc}\cdot\mathrm{dataI}\text{.eval}\bigl(\mathrm{nestedRelativeSplitAdd}\ hI\ (y,c')\bigr).
\]
The theorem `weakShellAveraging` proves `WeakShellAveragingStatement fam J hK hKM` for every
`hKM`.

Hypotheses 1 and 2 concern the ordinary pairings of `A`, `g`, `B j`, `h l` exactly as given.
They agree with Delorme's extended pairings only for the functions described above: for instance,
by (4.6) (journal p. 17) a nonzero Eisenstein series on the imaginary axis induced from a proper
parabolic lies in \(\mathcal A^{temp,c}(G)\), so its extended pairing with itself along \(G\) is
zero, while its ordinary self-pairing is the integral of its squared modulus.

## The proof

- *The Haar scale.* `intrinsicNestedLeviIsoHaar` (module
  `Langlands.Global.AdelicNestedCorootIwasawaMeasure`) gives a scalar `s` by which
  `normOnePointsIso` carries the Haar measures of the norm-one groups and `normOneQuotientIso`
  the quotient Haar measures. Two positive multiples of the Haar measure of the norm-one points of
  \(M_I\) that are images of the same measure under the same map coincide; evaluating them on a
  compact neighbourhood of `1` (positive and finite Haar measure) gives `s = sc`.
- *The nested pairing.* `nestedNormalizedPairing` (module
  `Langlands.Global.AdelicNestedNormalizedPairing`), applied with the quotient statement for
  `s = sc`, the invariance of `A` and `g` and the integrability of hypothesis 1 at the nested
  coordinates, gives
  \[
  \int_K(\mathrm{low})\text{.normalizedPairing}\ KM\ L_I\ \mathrm{splitPoint}[\mathrm{low},L_I,c']\
    (S_kA)\ (S_kg)\,dk=\mathrm{sc}\cdot\mathrm{normalizedPairing}\ K\ I\
    \mathrm{splitPoint}[\mathrm{fam},I,\mathrm{nestedRelativeSplitAdd}\ hI\ (y,c')]\ A\ g,
  \]
  with \(S_k\) = `fam.normalizedRelativeLeviSlice y k`; by hypothesis 1 the right side is
  `sc · dataI.eval (nestedRelativeSplitAdd hI (y, c'))`.
- *The pairing at one `k`.* The lower pairing integrand is evaluated at points
  \(\mathrm{splitPoint}\cdot\dot q\cdot k'\) with \(\dot q\) a norm-one point of the Levi factor
  of \(L_I\) and \(k'\in KM\); these are norm-one points of \(M(\mathbb A)\) (the relative split
  point lies in \(M(\mathbb A)^1\), the norm-one points map to norm-one points, and the compact
  `KM` lies in \(M(\mathbb A)^1\)). There hypotheses 4 and 5 apply, and the integrand of
  \((S_kA,S_kg)\) is \(\sum_{p}\alpha_{p_1}(y,k)\overline{\beta_{p_2}(y,k)}\) times the integrand
  of \((B_{p_1},h_{p_2})\). Integrating term by term (each term integrable by hypothesis 2) gives
  \[
  (\mathrm{low})\text{.normalizedPairing}\ \ldots\ (S_kA)\ (S_kg)
    =\sum_p\alpha_{p_1}(y,k)\,\overline{\beta_{p_2}(y,k)}\,(Ei\ p)\text{.eval}(c').
  \]
- *Integration over `K`.* Integrating this finite sum over `K` term by term (hypothesis 3) gives
  the left side of the conclusion.

The two auxiliary lemmas are proved from the chart property of `relativeCorootHaar` and from
`normalizedPairing_finsetSum`.

## Source

P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107:
section 3.3, (3.5), (3.6) and Lemma 3.8 (iv) (journal p. 14); the pairing \((\varphi,\psi)^X_P\)
and \(p_P(\varphi,\psi)\) (journal p. 15); (7.9) (journal p. 25); the proof of Lemma 7.2,
"integrating over \(K\)" (journal p. 29).
