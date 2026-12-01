# Assembling the averaging identity from the Levi slices of the weak constant terms

In the proof of Lemma 7.2 (journal p. 29), Delorme first writes \(J_Q(T,\lambda)^Z\) as the
integral over \(\mathfrak a^{G,++}_Q(T+S,T)\times K\), in \((X,k)\), of the sum over the
standard parabolic subgroups \(R_1\) of \(M_Q\) of the regularized Levi pairings
\(r^T_{R_1}\bigl(([E(\lambda)^w_Q]_{M_Q,k})^w_{R_1},([\Phi^w_Q]_{M_Q,k})^w_{R_1}\bigr)^{X+Z}\).
For each \(R_1\) let \(P_1\subset Q\) be the standard parabolic subgroup of \(G\) with
\(P_1\cap M_Q=R_1\). "Using Lemma 3.8 (iv), the definition (7.9), for \(M_Q\) and \(R_1\), and
integrating over \(K\), one sees" that \(J_Q(T,\lambda)^Z\) is the sum over these \(P_1\) of
regularized integrals, over \(\mathfrak a^{G,++}_Q(T+S,T)+\mathfrak a^{M_Q}_{P_1\cap M_Q,-}(T)\),
of \(p_{P_1}(E(\lambda)^w_{P_1},\Phi^w_{P_1})(X+Z)\). Here \(p_{P_1}\) is the integrand of the
regularized face integrals, not a regularized pairing; the pairings \(r^T_{R_1}\) are unfolded by
(7.9) into regularized integrals of \(p_{R_1}\). The ingredients are these.

- *Normalized restriction* ((3.5), journal p. 14), defined for arbitrary functions: for a
  standard parabolic subgroup \(P'\), a function \(\varphi\) on \(G(\mathbb A)\) and \(k\in K\),
  \(\varphi_{M_{P'},k}(m)=e^{-\rho_{P'}(H_{P'}(m))}\varphi(mk)\) for \(m\in M_{P'}(\mathbb A)\).
- *Lemma 3.8 (iv)* (journal p. 14, from the second assertion of (3.6)). With Delorme's nested
  parabolics \(Q\subset P\) renamed \(P_1\subset Q\) (so \(R_1=P_1\cap M_Q\)), it says: for a
  tempered automorphic form \(\varphi\) on \(G(F)\backslash G(\mathbb A)\) and \(k\in K\),
  \[
  (\varphi^w_{P_1})_{M_{P_1},k}=\bigl[\bigl((\varphi^w_Q)_{M_Q,k}\bigr)^w_{R_1}\bigr]_{M_{P_1},1}.
  \]
  The left side is \(m\mapsto e^{-\rho_{P_1}(H_{P_1}(m))}\varphi^w_{P_1}(mk)\) on
  \(M_{P_1}(\mathbb A)\), with the half-modulus of \(P_1\). On the right one restricts
  \(\varphi^w_Q\) to \(M_Q\) with the half-modulus of \(Q\), takes the weak constant term along
  \(R_1\), and restricts the result to \(M_{P_1}(\mathbb A)\) with the final factor
  \(e^{-\rho_{R_1}(H_{P_1}(m))}\).
- *The pairing and its extension* (journal p. 15, after (3.7)): for
  \(\varphi\in\mathcal A^2_P(G)\) and a tempered \(\psi\),
  \(p_P(\varphi,\psi)(X)=(\varphi,\psi)^X_P\) is \(e^{-2\rho_P(X)}\) times the integral of
  \(\varphi\,\overline\psi\) at the split point \(\exp_P X\) over \([M_P]^1\times K\), where
  \([M_P]^1=M_P(F)\backslash M_P(\mathbb A)^1\). (The display on journal p. 15 writes the domain
  without the rational quotient; the quotient is needed and is the convention of the measure
  \(dm^1_Q\) on \([M_Q]^1\) in the integration formula (7.7), journal p. 24.) Here
  \(\mathcal A^2_P(G)\) consists of normalized forms (journal pp. 9–10) of finite norm, and
  \(\mathcal A^{temp,c}_P(G)\) is the subspace of tempered forms \(\psi\) with
  \(p_P(\varphi,\psi)=0\) for all \(\varphi\in\mathcal A^2_P(G)\); its elements need not be
  normalized. For \(\varphi=\varphi_1+\varphi_2\) in the direct sum
  \(\mathcal A^{temp,c}_P(G)\oplus\mathcal A^2_P(G)\) the extended pairing is
  \(p_P(\varphi,\psi)=p_P(\varphi_2,\psi)\).
- *The regularized pairing* (7.9) (journal p. 25): for \(\varphi=\varphi_1+\varphi_2\) in that
  direct sum, \(r^T_Q(\varphi_\lambda,\Psi)^Z\) is the regularized integral of
  \(e^{\lambda(X)}p_Q(\varphi,\Psi)(X)\), extended linearly to finite sums of twists; so only the
  square-integrable summands are retained, and the character factors multiply the pairing.

Comparing the integrands after integration over \(K\) amounts to an identity of exponential
polynomials: the \(K\)-average of the lower exponential polynomials \(p_{R_1}\) of the restricted
weak constant terms equals, up to the Haar scale of the Levi identification, the exponential
polynomial \(p_{P_1}\) at the nested coordinates. The module
`Langlands.Global.AdelicWeakShellAveraging` proves this identity when the restrictions of the
two arguments are given as finite combinations of functions with known lower expansions. This
module derives those inputs from the weak constant term data of a function `f` and a test
function `Φ`, in the Library's finite-twist formulation of the extended pairings, with
\(Q=P_J\), \(P_1=P_I\) and \(R_1=L_I\). Its hypotheses include the orthogonality, along \(L_I\),
of the restrictions of the remainders of the finite-twist decompositions along \(P_I\)
(hypothesis 13 below); the module does not prove that hypothesis.

## Data and notation

- `F` is a number field, `G` an affine group scheme over `Spec F`, locally of finite type, with
  affine structure morphism, and `fam` a standard parabolic family of `G` (its fields give the
  connected reductivity of `G`, the standard parabolics `P_I` with Levi factors `M_I`, unipotent
  radicals and relative simple roots and coroots, indexed by the standard indices `Idx`). `J` is
  a standard index and `M = fam.M J`.
- `rho : MatrixRepresentation G (Fin N)` is the matrix embedding defining the norms of
  automorphic forms; `hsmooth` is a smooth structure of relative dimension `d` on `G` and `hcalc`
  an adelic differential commutator for it. For \(M_J\), `rhoM` is the restriction of `rho` along
  \(M_J\to P_J\to G\), `hsM = fam.leviSmooth J` and `hcM` the commutator built from `hsM`.
- `K` is a subgroup of \(G(\mathbb A)\) with `hK : IsIwasawaCompact (fam.p fam.bot) K` (`K` is
  compact and \(P_0(\mathbb A)K=G(\mathbb A)\)); `dk` is its Haar probability measure
  `compactHaarProbability`. `Kinf` is the inverse image of `K` in \(G(\mathbb A_\infty)\), `KM`
  its inverse image in \(M_J(\mathbb A)\), with a fixed
  `hKM : IsIwasawaCompact ((low).p (low).bot) KM`, and `KMinf` the inverse image of `KM` in
  \(M_J(\mathbb A_\infty)\).
- `low = fam.intrinsicStandardFamily J` is the standard parabolic family of \(M_J\). For `I ≤ J`
  (`hI`), \(L_I\) = `fam.intrinsicStandardIndex J I hI` is the standard index of `low` with the
  same simple roots as `I`; its standard parabolic is \(P_I\cap M_J\).
  `fam.intrinsicNestedLeviIso J I hI` identifies the Levi factor of \(L_I\) with \(M_I\), and
  `normOnePointsIso` is the induced isomorphism of the groups of norm-one adelic points.
- `X` is the coordinate space `fam.relativeSimpleRoots J → ℝ`. For `y : X` and `k ∈ K`,
  `fam.normalizedRelativeLeviSlice y k f` is the function on \(M_J(\mathbb A)\) whose value at
  `m` is \(f(a_y\,m\,k)\) divided by the half-modulus of \(P_J\) at \(a_y m\), where \(a_y\) is the
  relative split point of \(P_J\) with coordinates `y`: Delorme's \(f_{M_J,k}\) of (3.5) evaluated
  at \(a_y m\).
- `fam.IsWeakConstantTerm hsmooth Kinf rho I f E` says that `E` is the weak constant term
  \(f^w_{P_I}\) (Definition 3.7, journal p. 13): the sum of the terms with unitary exponents of a
  decomposition (3.2) (journal p. 10) of the constant term \(f_{P_I}\) into automorphic functions
  on \(U_I(\mathbb A)M_I(F)\backslash G(\mathbb A)\). `(low).IsAutomorphicOn hsM KMinf rhoM
  (low).top E` says that `E` is an automorphic function on \(M_J(F)\backslash M_J(\mathbb A)\);
  the `low` versions of all notions are those for \(M_J\), `KM`, `KMinf`, `rhoM`, `hsM`, `hcM`.
- `hKI.parameterTwist φ λ` (for `hKI : IsIwasawaCompact (fam.p I) K`) is the twist
  \(\varphi_\lambda(g)=e^{\lambda(H_{P_I}(g))}\varphi(g)\) of journal p. 9, the height being read
  off an Iwasawa decomposition. `fam.isIwasawaCompact_index hK I` is the Iwasawa coverage for
  \(P_I\) deduced from `hK`.
- `fam.IsSquareIntegrableOrthogonal K hKc rho hsmooth hcalc I f` is the Library's form of the
  vanishing condition defining \(\mathcal A^{temp,c}_{P_I}(G)\): for every
  \(\varphi\in\mathcal A^2_{P_I}(G)\) and every point \(x\) of the positive split component of
  \(P_I\), the integrand \((k,q)\mapsto\varphi(x\,\dot q\,k)\overline{f(x\,\dot q\,k)}\) on
  \(K\times M_I(F)\backslash M_I(\mathbb A)^1\) is integrable, with integral zero, for the product
  of the Haar probability measure of `K` and the quotient Haar measure; here \(\dot q\) =
  `Quotient.out q` is the chosen representative of `q`. It applies to arbitrary functions `f`
  (for functions not left invariant under \(M_I(F)\) it depends on the chosen representatives)
  and does not say that `f` is tempered or automorphic.
- `fam.IsSquareIntegrableTwistDecomposition rho hsmooth hcalc hKI E s φ` says that every `φ λ`,
  `λ ∈ s`, lies in \(\mathcal A^2_{P_I}(G)\) (`IsSquareIntegrableInducedForm`) and that
  \(E-\sum_{\lambda\in s}(\varphi_\lambda)_\lambda\) satisfies `IsSquareIntegrableOrthogonal`.
  It is the Library's finite-twist formulation of the first arguments of (7.9): the forms `φ λ`
  play the role of the retained square-integrable summands, the twists carry the character
  factors, and the remainder is required to satisfy only the orthogonality condition above.
- `fam.normalizedPairing K hKc I x f g` is the inverse square of the half-modulus of \(P_I\) at
  `x` times the integral of \((k,q)\mapsto f(x\,\dot q\,k)\overline{g(x\,\dot q\,k)}\) over
  \(K\times M_I(F)\backslash M_I(\mathbb A)^1\): Delorme's \((f,g)^X_{P_I}\) at
  \(x=\exp_{P_I}X\), at chosen representatives.
- `UnitaryPairingExpansion I` is a finite set of unitary exponents with polynomial coefficients in
  the coordinates indexed by the relative simple roots of `I`; `eval c` is the exponential
  polynomial at the coordinate vector `c`. `fam.nestedRelativeSplitAdd hI (y, c')` is the
  coordinate vector, at the level `I`, of the sum of the split vector of `y` for `J` and the split
  vector of `c'` for \(L_I\) in \(M_J\).
- `fam.IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK z E Φ e` says: for every standard
  index `Q` there are weak constant terms \(E_Q\) of `E` and \(\Phi_Q\) of `Φ` along \(P_Q\) (for
  `Kinf`), and a finite-twist decomposition \((s,\varphi)\) of \(E_Q\), such that at every
  positive split point of \(P_Q\) with coroot coordinates `c` the pairing integrands of the
  central translates by `z` of the twists \((\varphi_\lambda)_\lambda\) against that of \(\Phi_Q\)
  are integrable and their normalized pairings sum to `(e Q).eval c`. The remainder of the
  decomposition does not enter. In this module `z = 1`, the trivial central translate (Delorme's
  \(Z=0\)).

## The statement

**`WeakShellAveragingOfSlicesStatement fam J hK rho hsmooth hcalc hKM`** says: assume

1. `K` is a maximal compact subgroup of \(G(\mathbb A)\) (`IsMaximalCompactSubgroup F G K`);
2. `rho` is a closed matrix embedding (`IsClosedSubgroup rho`);
3. `KM` is a maximal compact subgroup of \(M_J(\mathbb A)\) (`IsMaximalCompactSubgroup F M KM`);
4. `sc : Idx → ℝ≥0` is such that, for every `I ≤ J`,
   `normOnePointsIso (fam.intrinsicNestedLeviIso J I hI)` carries the Haar measure of the
   norm-one points of the Levi factor of \(L_I\) to `sc I` times the Haar measure of the norm-one
   points of \(M_I\) (both are `Measure.haar`);

let `f Φ ψ : G(𝔸) → ℂ` and `data : ∀ I, fam.UnitaryPairingExpansion I` be such that

5. `f` is continuous and left invariant under \(G(F)\);
6. `fam.IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK 1 f Φ data`;
7. `fam.IsWeakConstantTerm hsmooth Kinf rho J f ψ` (\(\psi=f^w_{P_J}\));

let `Iu`, `Iv` be finite types with `Iv` nonempty, `α : Iu → X → K → ℂ`, `β : Iv → X → K → ℂ`,
`EL : Iu → M(𝔸) → ℂ`, `Φl : Iv → M(𝔸) → ℂ` and
`Ei : Iu × Iv → ∀ L, (low).UnitaryPairingExpansion L` be such that

8. every \((y,k)\mapsto\alpha_j(y,k)\) and every \((y,k)\mapsto\beta_l(y,k)\) is continuous on
   `X × K`;
9. every `EL j` is automorphic on \(M_J(F)\backslash M_J(\mathbb A)\)
   (`(low).IsAutomorphicOn hsM KMinf rhoM (low).top (EL j)`);
10. *slice of \(\psi\)*: for all `y` and `k`,
    `fam.normalizedRelativeLeviSlice y k ψ = ∑ j, α j y k • EL j` as functions on all of
    \(M_J(\mathbb A)\);
11. *slices of the test terms*: for every `I ≤ J` and every `χ` with
    `fam.IsWeakConstantTerm hsmooth Kinf rho I Φ χ` there are `weak : Iv → M(𝔸) → ℂ` with
    `(low).IsWeakConstantTerm hsM KMinf rhoM L_I (Φl l) (weak l)` for every `l`, and
    `fam.normalizedRelativeLeviSlice y k χ m = ∑ l, β l y k * weak l m` for all `y`, `k` and all
    norm-one points `m` of \(M_J(\mathbb A)\);
12. *lower expansions*: for every pair `p`,
    `(low).IsWeakConstantTermPairingExpansion hsM hcM rhoM hKM 1 (EL p.1) (Φl p.2) (Ei p)` (the
    lower data are given for every standard index of `low`; only the indices \(L_I\) are used);
13. *orthogonality of the sliced remainders*: for every `I ≤ J`, every `EI` with
    `fam.IsWeakConstantTerm hsmooth Kinf rho I f EI`, every `s`, `φ` with
    `fam.IsSquareIntegrableTwistDecomposition rho hsmooth hcalc hKI EI s φ`, where
    `hKI = fam.isIwasawaCompact_index hK I`, and all `y`, `k`, the function
    `fam.normalizedRelativeLeviSlice y k (EI - ∑ λ ∈ s, hKI.parameterTwist (φ λ) λ)`
    satisfies `(low).IsSquareIntegrableOrthogonal KM … rhoM hsM hcM L_I` (the omitted argument is
    the compactness of `KM` given by Iwasawa coverage for the parabolic of \(L_I\)).

Then for every `I ≤ J` (`hI`), every `y : X` and every coordinate vector `c'` of \(L_I\),
\[
\sum_{p\in Iu\times Iv}\Bigl(\int_K\alpha_{p_1}(y,k)\,\overline{\beta_{p_2}(y,k)}\,dk\Bigr)\,
  (Ei\ p\ L_I)\text{.eval}(c')
  =\mathrm{sc}\ I\cdot(\mathrm{data}\ I)\text{.eval}\bigl(\mathrm{nestedRelativeSplitAdd}\ hI\
  (y,c')\bigr).
\]
The theorem `weakShellAveragingOfSlices` proves `WeakShellAveragingOfSlicesStatement fam J hK rho
hsmooth hcalc hKM` for every `hKM`.

*How the statement is meant to be applied.* With `f` an Eisenstein series and `Φ` a test
function, `data I` describes the exponential polynomial \(p_{P_I}(f^w_{P_I},\Phi^w_{P_I})\) in
the finite-twist formulation, at the trivial central translate. Hypotheses 10 and 11 are the finite decompositions of the
restricted weak terms in the compact variable and in the functions on \(M_J(\mathbb A)\), which
in Delorme's argument come from \(K\)-finiteness and from the lower-rank weak constant terms;
hypothesis 12 describes the lower exponential polynomials \(p_{L_I}\) of the pairs. Hypothesis 13
imposes the Lean orthogonality condition along \(L_I\) on the slice of the ambient remainder;
the finite-twist decompositions of hypotheses 6 and 12 impose orthogonality only on the
remainders of their own decompositions. Delorme does not state hypothesis 13 separately, and the
module does not prove it. All the decompositions and expansions are hypotheses: the module proves
no analytic fact about Eisenstein series.

## The proof

Fix `I ≤ J`, `y` and `c'`. `K` is compact by `hK`.

- *The ambient data at `I`.* Hypothesis 6 at `I` gives weak constant terms \(E_I\) of `f` and
  \(\Phi_I\) of `Φ` along \(P_I\), a finite-twist decomposition \((s,\varphi)\) of \(E_I\), and the
  expansion of the pairings of the twists against \(\Phi_I\) by `data I` (the central translate
  by `1` is the identity). Hypothesis 11 with \(\chi=\Phi_I\) gives the lower test terms
  `weak l` and the slice identity for \(\Phi_I\).
- *The lower witnesses and their alignment.* Hypothesis 12 at \(L_I\) gives, for each pair
  \(p=(j,l)\), weak constant terms \(E'_p\) of `EL j` and \(\Phi'_p\) of `Φl l` along \(L_I\), a
  finite-twist decomposition \((t_p,\varphi'_p)\) of \(E'_p\), and the expansion `Ei p L_I`. Fix
  \(l_0\in Iv\) and let \(B_j=\sum_{\mu\in t_{(j,l_0)}}(\varphi'_{(j,l_0),\mu})_\mu\). By
  `IsWeakConstantTerm.unique` (module `Langlands.Global.AdelicWeakConstantTermDirectness`),
  \(E'_{(j,l)}=E'_{(j,l_0)}\) and \(\Phi'_{(j,l)}=\) `weak l`. Hence the decomposition of
  \((j,l_0)\) is also one of \(E'_{(j,l)}\), and
  `IsSquareIntegrableTwistDecomposition.twistSum_eq` (module
  `Langlands.Global.AdelicSquareIntegrableTwistUniqueness`) identifies the twist sum of
  \((j,l)\) with \(B_j\). With `IsNormalizedPairingExpansion.sum_splitPoint` (module
  `Langlands.Global.AdelicWeakShellAveraging`), for every coordinate vector `c''` of \(L_I\) the
  pairing integrand of \(B_j\) against `weak l` at the relative split point is integrable and
  the normalized pairing is `(Ei (j, l) L_I).eval c''`.
- *Invariance.* Every `φ λ` is left invariant under \(U_I(\mathbb A)M_I(F)\), hence so is its
  twist (`IsIwasawaCompact.isLeftInvariantUnder_parameterTwist`, module
  `Langlands.Global.AdelicParameterTwistAutomorphyReduction`), and the retained sum
  \(A=\sum_{\lambda\in s}(\varphi_\lambda)_\lambda\) is left invariant under \(M_I(F)\). The weak
  term \(\Phi_I\) is automorphic on \(U_I(\mathbb A)M_I(F)\backslash G(\mathbb A)\)
  (`IsWeakConstantTerm.isAutomorphicOn`), hence left invariant under \(M_I(F)\).
- *Integrability of the coefficients.* By hypothesis 8 and the compactness of `K`, every
  \(k\mapsto\alpha_j(y,k)\overline{\beta_l(y,k)}\) is continuous on the compact space `K`, hence
  integrable for `dk`.
- *The slice of the retained part.* `weakShellSquareIntegrableSlice` (module
  `Langlands.Global.AdelicWeakShellSquareIntegrableSlice`), applied with hypotheses 1, 2, 3, 5,
  7, the weak term \(E_I\) and its decomposition, the functions `EL j` (hypothesis 9) with the weak
  terms \(E'_{(j,l_0)}\) and decompositions \((t_{(j,l_0)},\varphi'_{(j,l_0)})\), the coefficients
  \(a_j=\alpha_j(y,k)\), hypothesis 10 and hypothesis 13, gives
  `fam.normalizedRelativeLeviSlice y k A = ∑ j, α j y k • B j` on \(M_J(\mathbb A)\), in
  particular at its norm-one points.
- *Averaging.* `weakShellAveraging` (module `Langlands.Global.AdelicWeakShellAveraging`), applied
  with the scale `sc I` (hypothesis 4), `A`, `g = Φ_I`, `dataI = data I`, `B`, `h = weak`, the
  lower expansions `Ei p L_I`, `α`, `β` and the facts above, gives the conclusion.

## Source

P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107:
the twists \(\varphi_\lambda\) (journal p. 9); normalized forms (journal pp. 9–10); (3.2) (journal
p. 10); Definition 3.7 (journal p. 13); (3.5), (3.6) and Lemma 3.8 (iv) (journal p. 14); the
pairing \((\varphi,\psi)^X_P\), \(\mathcal A^{temp,c}_P(G)\), the direct sum with
\(\mathcal A^2_P(G)\) and the extended pairing \(p_P\) (journal p. 15); the integration formula
(7.7) and the measure \(dm^1_Q\) on \([M_Q]^1\) (journal p. 24); (7.9) (journal p. 25);
Lemma 7.2 (journal p. 26) and its proof, "Using Lemma 3.8 (iv), the definition (7.9), for
\(M_Q\) and \(R_1\), and integrating over \(K\)" (journal p. 29).
