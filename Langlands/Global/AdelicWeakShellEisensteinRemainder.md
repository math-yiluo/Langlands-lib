# Weak shell remainder data for an Eisenstein series and a test form

In the proof of Lemma 7.2 (journal p. 26), Delorme treats the shell of a proper standard
parabolic \(Q\) in two steps. First, the integral \(I_Q(T,\lambda)^Z\) of
\(E(\lambda)\overline{\Phi}\) over the shell is compared with the integral
\(I^w_Q(T,\lambda)^Z\) of the product of the weak constant terms
\(E(\lambda)^w_Q\,\overline{\Phi^w_Q}\): "It follows from (7.17), (7.18), as well as the tempered
estimate for \(\Phi\) and the uniform estimate for Eisenstein series (cf. Proposition 4.1)" that
the difference (7.22) is bounded by a function of type (7.21) (journal p. 28); (7.17) and (7.18)
(journal p. 27) are pointwise bounds for \(\Phi-\Phi^w_Q\) and \(E(\lambda)-E(\lambda)^w_Q\) on
the shell. Second, by (7.23) (journal p. 28) \(I^w_Q(T,\lambda)^Z\) is an integral over
\(\mathfrak a_Q^{G,++}(T+S,T)\times K\) of truncated Levi pairings; the induction hypothesis for
\(M_Q\) bounds its difference with \(J_Q(T,\lambda)^Z\) by a function of type (7.21), and
\(J_Q(T,\lambda)^Z\) is then written as a sum over the standard parabolics \(P_1\subseteq Q\) of
regularized integrals of the exponential polynomials \(p_{P_1}\) (journal pp. 28–29).

The predicate `HasWeakShellRemainderData` of the module
`Langlands.Global.AdelicProperShellRemainderBounds` records, for one shell, the pointwise bounds
of the first step together with the outcome of the second step: a bound of type (7.21) for the
weak shell integral minus the weighted relative face integrals. This module proves that
predicate for \(Q=P_J\), the Eisenstein series \(E(\lambda)=E(\varphi,\lambda)\) of a
square-integrable inducing form at imaginary parameters \(\lambda\) and a test form \(\Phi\). The
pointwise bounds remain hypotheses; they are stated directly with the weak constant terms as
functions on \(G(\mathbb A)\). The module combines the following Library statements:

- `weakShellLeviModelOfEisenstein` (module `Langlands.Global.AdelicWeakShellEisensteinModel`):
  it provides the weak constant terms `ψ x` of the Eisenstein series along \(P_J\), an open dense
  set `Good` of parameters and, for functions on \(P_J(F)\backslash G(\mathbb A)^1\) that descend
  from `ψ x` and from the weak constant term of \(\Phi\), the predicate `HasWeakShellLeviModel`;
- `IsWeakConstantTerm.isAutomorphicOn` (module
  `Langlands.Global.AdelicWeakConstantTermDirectness`): a weak constant term along \(P_J\) is
  automorphic on \(N_J(\mathbb A)M_J(F)\backslash G(\mathbb A)\), so it descends to a continuous
  function on \(P_J(F)\backslash G(\mathbb A)^1\);
- `characteristicShellErrorIntegral_of_onPoints` (module
  `Langlands.Global.AdelicCharacteristicShellErrorIntegral`): a measurable function on
  \(P_J(F)\backslash G(\mathbb A)^1\) with a majorant \(w^2E\) at the shell points is integrable
  on the lifted shell;
- `weakShellRemainderData_of_leviModel` (module `Langlands.Global.AdelicWeakShellLeviModel`):
  `HasWeakShellLeviModel` and the pointwise bounds give `HasWeakShellRemainderData`.

Compared with `WeakShellLeviModelOfEisensteinStatement`, the statement of this module no longer
quantifies over functions `u₀`, `v₀` on \(P_J(F)\backslash G(\mathbb A)^1\) (they are constructed
in the proof) and no longer assumes the integrability of their product on the lifted shells (it
is deduced from the pointwise bounds).

The statement is conditional. It assumes `IntertwiningSquareIntegrableExpansionStatement`,
`EisensteinWeakBruhatConstantTermStatement` (Delorme (4.3), journal p. 16) and
`EisensteinImaginaryContinuationStatement` as hypotheses, and the truncation estimate for
\(M_J\) (the induction hypothesis). For the parameters of a bounded set \(B_0\) it moreover
assumes that the given ambient data are weak pairing expansions and regular, that the sliced
remainders of the finite-twist decompositions of the weak constant terms of \(E(\lambda)\) are
orthogonal along the lower indices, and the pointwise bounds of type (7.17), (7.18). The module
proves none of these.

## Data and notation

The notation is that of the pages of `Langlands.Global.AdelicWeakShellEisensteinModel`,
`Langlands.Global.AdelicWeakShellLeviModel` and
`Langlands.Global.AdelicProperShellRemainderBounds`. In brief:

- `F` is a number field, `G` an affine group scheme over `Spec F` whose structure morphism is
  affine and locally of finite type, and `fam` a standard parabolic family of `G`; its fields
  give the connected reductivity of `G`, the maximal split torus `fam.T`, the relative roots and
  coroots, and the standard parabolics \(P_I\) = `fam.p I` with Levi factors \(M_I\) = `fam.M I`
  and unipotent radicals \(N_I\), indexed by the standard indices `Idx` (sets of simple relative
  roots; `fam.bot` is the empty set, the index of the minimal standard parabolic \(P_0\)). `J` is
  a standard index, \(M=M_J\), and `low = fam.intrinsicStandardFamily J` is the standard
  parabolic family of \(M_J\), with standard indices `L` (type `IdxL`) and parabolics \(P^M_L\) =
  `(low).P L`. For `I ≤ J`, \(L_I\) = `fam.intrinsicStandardIndex J I hI` is the index of `low`
  with the simple roots of `I`.
- `rho : MatrixRepresentation G (Fin N)` is a matrix representation, `hsmooth` a smooth structure
  of relative dimension `d` on `G` and `hcalc` an adelic differential commutator for it. On
  \(M_J\) the module uses `rhoM` (the restriction of `rho` along \(M_J\to P_J\to G\)),
  `hsM = fam.leviSmooth J` and the commutator `hcM` built from `hsM`.
- `K` is a subgroup of \(G(\mathbb A)\) with `hK : IsIwasawaCompact (fam.p fam.bot) K` (`K` is
  compact and \(P_0(\mathbb A)K=G(\mathbb A)\)); `Kinf` is its inverse image in
  \(G(\mathbb A_\infty)\), `KM` its inverse image in \(M_J(\mathbb A)\) and `KMinf` the inverse
  image of `KM` in \(M_J(\mathbb A_\infty)\).
- `C` is a choice of compact factors of `G` for the minimal parabolic (compact sets
  \(\Omega_N\subseteq N_0(\mathbb A)\), \(\Omega_M\subseteq M_0(\mathbb A)^1\) and a compact
  subgroup of \(G(\mathbb A)\)); `IsRationalCovering C` is Delorme's pair of rational coverings
  (7.1) (journal p. 22), \(N_0(\mathbb A)=N_0(F)\Omega_N\) and
  \(M_0(\mathbb A)^1=M_0(F)\Omega_M\). `CM` are compact factors of `low`.
- `fam.IsTruncationHaarWeight hK vol` (module `Langlands.Global.AdelicTruncationHaarWeight`) says
  that `vol I > 0` and that the relative coroot coordinates carry `vol I` times the relative
  coroot product measure to the Haar measure of \(G(\mathbb A)^1\), for every standard index `I`;
  `(low).IsTruncationHaarWeight hKM volM` is the same for \(M_J\).
- `cutoff = fam.intrinsicLeviTruncationParameter J` projects `V fam.T` onto the coroot span of
  \(M_J\); it maps \(T_0\) to \(T_{0,M_Q}=T_0-T_{0,Q}\) (journal p. 23).
  `(low).TruncationEstimateAtStatement hKM CM T₁ volM` (module
  `Langlands.Global.AdelicCompactTruncationEstimateReduction`) is the conclusion of Theorem 7.1
  for \(M_J\) with the compact subgroup `KM`, compact factors `CM`, base point `T₁` and weights
  `volM`.
- `X` is the coordinate space `fam.relativeSimpleRoots J → ℝ`. For `y : X`, `k ∈ K` and a
  function `f` on \(G(\mathbb A)\), `fam.normalizedRelativeLeviSlice y k f` is the function
  \(m\mapsto\delta_{P_J}^{1/2}(a_y m)^{-1}f(a_y\,m\,k)\) on \(M_J(\mathbb A)\), where \(a_y\) is
  the relative split point of \(P_J\) with coordinates `y`.
- `ComplexCharacterParameter F H` and `RealCharacterParameter F H` are the complex and real
  character parameters of \(H\); `imaginaryParameter F H` is \(\mu\mapsto i\mu\).
- `IsSquareIntegrableInducedForm K … (fam.p P) (fam.iU P) (fam.l P) φ` says that \(\varphi\) lies
  in Delorme's space \(\mathcal A^2_P(G)\) of the standard parabolic \(P\) = `fam.p P`;
  `hKP.eisensteinSeries φ λ` (for `hKP : IsIwasawaCompact (fam.p P) K`) is the Eisenstein series
  \(E(\varphi,\lambda)\) (the unconditional sum of its terms, zero where they are not summable).
  `IsMeromorphicInCoordinatesOn f U` says that `f` is meromorphic in linear coordinates with
  domain of holomorphy \(U\). `r.IsRegularParameter hA hT R λ` is \(R\)-regularity of \(\lambda\)
  for the root presentation `r` of \(P\).
- `IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ` says that \(\Phi\) is an
  automorphic form on \(G(F)\backslash G(\mathbb A)\) for `Kinf` and `rho`, transforms under a
  unitary character of the split component \(A_G\), and \(\Phi\,\sigma_{[G]}^{-m}\) is square
  integrable for some `m` (the remark before Lemma 7.10, journal p. 33).
- `fam.IsWeakConstantTerm hsmooth Kinf rho I f χ` says that \(\chi\) is a weak constant term
  \(f^w_{P_I}\) (Definition 3.7, journal p. 13): the sum of the terms with unitary exponents in a
  decomposition (3.2) (journal p. 10) of the constant term of \(f\) along \(P_I\). By
  `IsWeakConstantTerm.unique` (module `Langlands.Global.AdelicWeakConstantTermDirectness`) two
  weak constant terms of the same function along the same index are equal.
- `QG` is the quotient \(G(F)\backslash G(\mathbb A)^1\) (by `rationalNormOneSubgroup F G`) and
  `Y` the quotient \(P_J(F)\backslash G(\mathbb A)^1\) (by
  `parabolicRationalNormOneSubgroup (fam.p J)`), with quotient maps `LeftCosetSpace.mk` and, on
  `Y`, the quotient Haar measure `dY`. For \(g\in G(\mathbb A)^1\) write \([g]\) for its class in
  `QG` and \([g]_J\) for its class in `Y`.
- `eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)` is a choice of real coordinates; `fam.truncationSector eT δ`
  is the set of `t` with `eT.symm t` in the coroot span and \(\alpha(\mathrm{eT}^{-1}t)\ge
  \delta\lVert t\rVert\) for every simple relative root; `fam.IsRegularTruncationParameter R₀ T`
  says that `T` is in the coroot span with \(\alpha(T)\ge R_0\) for every simple relative root.
- For cutoffs `T`, `S`: `fam.presentedCharacteristicShellLift J hK C T₀ T S` is the lifted shell
  of `J` in `Y` between the cutoffs `T` and `T + S`, and
  `fam.characteristicShellPoints J hK C T₀ T S` is the set of points of \(G(\mathbb A)^1\) built
  from the compact factors whose height lies in this shell (module
  `Langlands.Global.AdelicCharacteristicShellMeasure`).
- `fam.minimalShellHalfModulus hK g` (module
  `Langlands.Global.AdelicCharacteristicShellErrorIntegral`) is the half-modulus
  \(\delta_{P_0}^{1/2}\) at the Iwasawa height of `g` for \(P_0\) and `K`; write \(w(g)\) for
  its norm. It takes the place of Delorme's factor \(e^{\rho(X)}\) in (7.17), (7.18); the page of
  `Langlands.Global.AdelicProperShellRemainderBounds` compares the two weights.
- `fam.IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK 1 E Φ e` says: for every standard
  index `I` there are weak constant terms \(E_I\) of `E` and \(\Phi_I\) of `Φ` along \(P_I\) and a
  finite-twist decomposition \((s,\varphi)\) of \(E_I\) such that, at every positive split point
  of \(P_I\) with coroot coordinates `c`, the pairing integrands of the twists against
  \(\Phi_I\) are integrable and their normalized pairings sum to `(e I).eval c` (the Library's
  finite-twist formulation of the exponential polynomials \(p_{P_I}\) of journal p. 15, at the
  trivial central translate `1`). `(e I).IsRegular` says that every coroot value of every listed
  exponent is nonzero.
- `fam.IsSquareIntegrableTwistDecomposition rho hsmooth hcalc hKI E s φ` (with
  `hKI = fam.isIwasawaCompact_index hK I`) says that each `φ λ`, `λ ∈ s`, lies in
  \(\mathcal A^2_{P_I}(G)\) and that the remainder \(E-\sum_{\lambda\in s}\) `hKI.parameterTwist
  (φ λ) λ` satisfies `IsSquareIntegrableOrthogonal`, the Library's form of the vanishing condition
  defining \(\mathcal A^{temp,c}_{P_I}(G)\) (journal p. 15): integrability and vanishing of the
  pairing integrals against every form of \(\mathcal A^2_{P_I}(G)\) at every positive split point,
  evaluated at chosen representatives (`Quotient.out`) of the rational Levi quotient. The `low`
  versions are the same notions for \(M_J\), `KM`, `KMinf`, `rhoM`, `hsM` and `hcM`.
- For `u : (Fin n → ℝ) → QG → ℂ`, `v : QG → ℂ` and data
  `data : (Fin n → ℝ) → ∀ I, fam.UnitaryPairingExpansion I`, the predicate
  `fam.HasWeakShellRemainderData hK C eT J T₀ R₀ vol u v data δ B₀` (module
  `Langlands.Global.AdelicProperShellRemainderBounds`) says: there are measurable functions
  `u₀ x` (for every `x`) and `v₀` on `Y` and constants \(M>0\), \(\varepsilon>0\), \(B\ge0\),
  \(\varepsilon'>0\), \(p\in\mathbb N\) such that for every \(x\in B_0\) and all `t`, `s` in
  `fam.truncationSector eT δ` with `T = eT.symm t` regular above \(R_0\), `S = eT.symm s` and
  \(\lVert s\rVert\le\lVert t\rVert\),
  1. for every `g` in `fam.characteristicShellPoints J hK C T₀ T S`,
     \[
     \lvert u_x[g]\rvert,\ \lvert v[g]\rvert\le w(g)\,M(1+\lVert t\rVert)^p,\qquad
     \lvert u_x[g]-u_{0,x}[g]_J\rvert,\ \lvert v[g]-v_0[g]_J\rvert
       \le w(g)\,M e^{-\varepsilon\lVert t\rVert};
     \]
  2. \[
     \Bigl\lVert\int_{\text{lifted shell}}u_{0,x}\,\overline{v_0}\,d\mathrm Y
       -\sum_{I\le J}\operatorname{vol}(I)\,A^x_{I,J}(T,S)\Bigr\rVert
       \le B\,e^{-\varepsilon'\lVert t\rVert},
     \]
     where \(A^x_{I,J}(T,S)\) = `(data x I).relativeFaceIntegral hIJ T S` is the relative face
     integral of `data x I` (module `Langlands.Global.AdelicRegularizedPairingIncrement`) and the
     sum is the finite sum over the indices \(I\le J\).

## The statement

**`WeakShellRemainderDataOfEisensteinStatement fam J hK C rho hsmooth hcalc`** says: assume

1. `IntertwiningSquareIntegrableExpansionStatement`, `EisensteinWeakBruhatConstantTermStatement`
   and `EisensteinImaginaryContinuationStatement`, each for all its data;
2. `0 < N` and `IsClosedSubgroup rho` (a closed matrix embedding);
3. `IsMaximalCompactSubgroup F G K`, and for every standard index `L` of `fam` the inverse image
   of `K` in \(M_L(\mathbb A)\) is a maximal compact subgroup of \(M_L(\mathbb A)\);
4. `J` is nonempty (`J.val.Nonempty`: \(P_J\) is not the minimal standard parabolic; `J` is not
   required to be proper);
5. `IsRationalCovering C`;
6. `hKM : IsIwasawaCompact ((low).p (low).bot) KM`, and `CM` compact factors of `low` with the
   rational covering property `IsRationalCovering CM` ((7.1), journal p. 22, for \(M_J\));
7. `vol` and `volM` with `fam.IsTruncationHaarWeight hK vol` and
   `(low).IsTruncationHaarWeight hKM volM`;
8. `T₀ : V fam.T` with `(low).TruncationEstimateAtStatement hKM CM (cutoff T₀) volM` (Theorem 7.1
   for \(M_J\) at the lower cutoff \(T_{0,M_Q}\));
9. `sc : Idx → ℝ≥0` such that, for every `I ≤ J`, `normOnePointsIso (fam.intrinsicNestedLeviIso J
   I hI)` carries the Haar measure of the norm-one points of the Levi factor of \(L_I\) to `sc I`
   times the Haar measure of the norm-one points of \(M_I\);
10. a standard index `P` and \(\varphi\) with `IsSquareIntegrableInducedForm K hK.isCompact rho
    hsmooth hcalc (fam.p P) (fam.iU P) (fam.l P) φ`, and `hKP : IsIwasawaCompact (fam.p P) K`;
11. a root presentation `r` of \(P\) with its Levi and split component in the family, whose
    maximal split torus is a subgroup (`Mono`), whose relative Weyl group is finite (`Fintype`)
    and whose split component maps injectively to that torus (`Mono`), together with `hA`, `hT`:
    the split component of `P` and the torus of `r` are split tori;
12. `E : ComplexCharacterParameter F (fam.P P) → G(𝔸) → ℂ` and a set `DE` of parameters such
    that `DE` contains every imaginary parameter, every \(\lambda\mapsto E(\lambda)(g)\) is
    meromorphic in coordinates with domain `DE`, and there is \(R\) with
    \(E(\lambda)=E(\varphi,\lambda)\) (`hKP.eisensteinSeries φ λ`) for every `r`-regular
    \(\lambda\) beyond \(R\);
13. a real-linear isomorphism `eI : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P P)`, and for
    every index `L` of `low` a real-linear isomorphism `eL L` from `Fin (nL L) → ℝ` to the real
    parameters of \(P^M_L\) and a complex-linear isomorphism `ecL L` from `Fin (nL L) → ℂ` to its
    complex parameters, with `ecL L (fun i => z i * I) = imaginaryParameter (eL L z)` for all
    `z`;
14. `eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)` and a real-linear isomorphism from the real character dual of
    the top parabolic of `low` to `Fin nZ → ℝ` (used only to apply
    `weakShellLeviModelOfEisenstein`);
15. `Φ ψΦ : G(𝔸) → ℂ` with `IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ` and
    `fam.IsWeakConstantTerm hsmooth Kinf rho J Φ ψΦ` (\(\psi_\Phi=\Phi^w_{P_J}\)).

Then there are functions `ψ : (Fin n → ℝ) → G(𝔸) → ℂ`, a set `Good` of parameters and a real
number `Rl` such that `Good` is open and dense in \(\mathbb R^n\), `ψ x` is a weak constant term of
\(E(i\,\mathrm{eI}(x))\) along \(P_J\) for every `x`
(`fam.IsWeakConstantTerm hsmooth Kinf rho J (E (imaginaryParameter F (fam.P P) (eI x))) (ψ x)`),
and the following holds. Let \(R_0\ge\) `Rl` with \(\alpha(T_0)\le R_0\) for every simple
relative root \(\alpha\), let \(\delta>0\), let \(B_0\subseteq\) `Good` be bounded, and let
`u : (Fin n → ℝ) → QG → ℂ`, `v : QG → ℂ` and
`data : (Fin n → ℝ) → ∀ I, fam.UnitaryPairingExpansion I` be such that

- (c) for every \(x\in B_0\),
  `fam.IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK 1 (E (imaginaryParameter F (fam.P P)
  (eI x))) Φ (data x)`;
- (d) `(data x I).IsRegular` for every \(x\in B_0\) and every `I ≤ J`;
- (e) *orthogonality of the sliced remainders*: for every \(x\in B_0\), every `I ≤ J`, every weak
  constant term `EI` of \(E(i\,\mathrm{eI}(x))\) along \(P_I\), every finite-twist decomposition
  \((s,\varphi_I)\) of `EI` (`fam.IsSquareIntegrableTwistDecomposition rho hsmooth hcalc hKI EI s
  φI`, `hKI = fam.isIwasawaCompact_index hK I`) and all `y : X`, `k ∈ K`, the function
  `fam.normalizedRelativeLeviSlice y k (EI - ∑ λ ∈ s, hKI.parameterTwist (φI λ) λ)` satisfies
  `(low).IsSquareIntegrableOrthogonal KM … rhoM hsM hcM L_I` (the omitted argument is the
  compactness of `KM` given by Iwasawa coverage for the parabolic of \(L_I\));
- (g) *pointwise bounds*: there are \(M_b>0\), \(\varepsilon_b>0\) and \(p\in\mathbb N\) such
  that for every \(x\in B_0\), all `t`, `s` in `fam.truncationSector eT δ` with `T = eT.symm t`
  regular above \(R_0\) and \(\lVert s\rVert\le\lVert t\rVert\), and every `g` in
  `fam.characteristicShellPoints J hK C T₀ T (eT.symm s)`,
  \[
  \lvert u_x[g]\rvert,\ \lvert v[g]\rvert\le w(g)\,M_b(1+\lVert t\rVert)^p,\qquad
  \lvert u_x[g]-\psi_x(g)\rvert,\ \lvert v[g]-\psi_\Phi(g)\rvert
    \le w(g)\,M_b e^{-\varepsilon_b\lVert t\rVert}.
  \]

Then `fam.HasWeakShellRemainderData hK C eT J T₀ R₀ vol u v data δ B₀`. The theorem
`weakShellRemainderDataOfEisenstein` proves `WeakShellRemainderDataOfEisensteinStatement fam J hK C
rho hsmooth hcalc`.

`ψ`, `Good` and `Rl` are chosen before \(R_0\), \(\delta\), \(B_0\), `u`, `v` and `data`; they
depend on \(\varphi\), `E`, \(\Phi\), \(\psi_\Phi\) and the coordinates. The statement does not
assert that functions `u`, `v` or data with (c), (d), (e), (g) exist, and it does not require
`u x` and `v` to be the restrictions of \(E(i\,\mathrm{eI}(x))\) and \(\Phi\) to
\(G(\mathbb A)^1\): hypothesis (g) is the only relation between `u`, `v` and the weak constant
terms. The labels (c), (d), (e) are those of the page of
`Langlands.Global.AdelicWeakShellEisensteinModel`; its hypotheses (a), (b) and (f) have no
counterpart here.

*Relation to the source.* In Delorme's proof `u x` and `v` are \(E(\lambda)\) and \(\Phi\) at
\(\lambda=i\,\mathrm{eI}(x)\), and `ψ x`, `ψΦ` are their weak constant terms along \(Q=P_J\). The
second pair of bounds in (g) stands for (7.18) and (7.17) (journal p. 27), with the weight
\(w(g)\) in place of \(e^{\rho(X)}\) and without the central variable \(Z\); Delorme derives
(7.17) from Lemma 5.2 and (7.18) from Lemma 5.3, for \(\lambda\) in the bounded subset
\(\Lambda\) of \(H_c\) of Lemma 7.2. The first pair stands for the polynomial bounds coming
from the uniform estimate for Eisenstein series (cf. Proposition 4.1) and the tempered estimate
for \(\Phi\), which he uses together with (7.17), (7.18) to obtain (7.22) (journal p. 28). The
module does not prove any of these bounds, and it does not show that they hold for the
parameters of `Good`. Since the weak constant term is unique (`IsWeakConstantTerm.unique`), the
function `ψ x` in (g) is the weak constant term of \(E(i\,\mathrm{eI}(x))\) along \(P_J\), whichever
way it was obtained. The set `Good` is the one produced by `weakShellLeviModelOfEisenstein`: it is
open and dense, and the statement does not relate it to Delorme's set \(H_c\) otherwise.
Hypotheses (c), (d) say that `data x` describes the exponential polynomials
\(p_{P_I}(E(\lambda)^w_{P_I},\Phi^w_{P_I})\) in the finite-twist formulation, with nonzero coroot
values; hypothesis (e) is not stated separately by Delorme, and the module does not prove it.
Item 2 of the conclusion is the Library's form, for one shell and without the central variable
\(Z\), of the bound for \(I^w_Q(T,\lambda)-J_Q(T,\lambda)\) (journal p. 29) together with the
expression of \(J_Q(T,\lambda)\) as a sum over the standard parabolics \(P_1\subseteq Q\). The
module proves no analytic fact about Eisenstein series beyond the Library theorems it applies and
its Lean hypotheses.

## The proof

- *The model.* `weakShellLeviModelOfEisenstein` with hypotheses 1–4 and 6–15 gives `ψ`, `Good`
  and `Rl`, the openness and density of `Good`, the weak constant term property of `ψ x`, and
  the implication of `WeakShellLeviModelOfEisensteinStatement`: for \(R_0\ge\) `Rl`,
  \(\delta>0\), bounded \(B_0\subseteq\) `Good`, functions `u₀ x`, `v₀` on `Y` descending from
  `ψ x` and `ψΦ`, and data with (c), (d), (e) and the integrability (f) of
  \(u_{0,x}\overline{v_0}\) on the lifted shells for \(x\in B_0\), the predicate
  `HasWeakShellLeviModel` holds. These `ψ`, `Good`, `Rl` are the witnesses.
- *Descent of the weak constant terms.* Fix \(R_0\), \(\delta\), \(B_0\), `u`, `v`, `data` with
  the hypotheses. By `IsWeakConstantTerm.isAutomorphicOn`, `ψ x` and `ψΦ` are automorphic on the
  parabolic quotient of \(P_J\) (`fam.IsAutomorphicOn hsmooth Kinf rho J`): in particular they
  are continuous and left invariant under `parabolicQuotientSubgroup F (fam.p J) (fam.iU J)
  (fam.l J)`, the subgroup \(N_J(\mathbb A)M_J(F)\) of \(G(\mathbb A)\). An element of
  `parabolicRationalNormOneSubgroup (fam.p J)` is the image of a rational point of \(P_J\), so it
  lies in `rationalImage F (fam.p J)`, which is contained in the parabolic quotient subgroup by
  `rationalImage_le_parabolicQuotientSubgroup` (the Levi decomposition of rational points); this
  is the private lemma `eisRem_invariant`. Hence \(h\mapsto\psi_x(h)\) and
  \(h\mapsto\psi_\Phi(h)\), restricted to \(G(\mathbb A)^1\), descend to functions `u₀ x` and
  `v₀` on `Y` (`LeftCosetSpace.lift`), with \(u_{0,x}[h]_J=\psi_x(h)\) and
  \(v_0[h]_J=\psi_\Phi(h)\) by definition. They are continuous (`LeftCosetSpace.continuous_lift`),
  hence measurable for the σ-algebra of `Y`, which contains the open sets (the instance of the
  module `Langlands.Automorphic.GroupSchemeRestrictionContinuousL2`).
- *Integrability on the lifted shells.* `characteristicShellErrorIntegral_of_onPoints`, with
  `IsRationalCovering C`, gives: if `f : Y → ℂ` is measurable, \(E\ge0\) and
  \(\lvert f[g]_J\rvert\le w(g)^2E\) for every `g` in
  `fam.characteristicShellPoints J hK C T₀ T S`, then `f` is integrable for `dY` on
  `fam.presentedCharacteristicShellLift J hK C T₀ T S` (the theorem also bounds the integral;
  that bound is not used). Let \(x\in B_0\) and `t`, `s` be as in (g), and put
  \(D=M_b(1+\lVert t\rVert)^p+M_b\). For a shell point `g`, the triangle inequality and (g) give
  \[
  \lvert\psi_x(g)\rvert\le\lvert u_x[g]\rvert+\lvert u_x[g]-\psi_x(g)\rvert
    \le w(g)\bigl(M_b(1+\lVert t\rVert)^p+M_be^{-\varepsilon_b\lVert t\rVert}\bigr)\le w(g)\,D,
  \]
  because \(e^{-\varepsilon_b\lVert t\rVert}\le1\), and likewise
  \(\lvert\psi_\Phi(g)\rvert\le w(g)D\). So
  \(\lvert u_{0,x}[g]_J\,\overline{v_0[g]_J}\rvert\le w(g)^2D^2\), and
  \(u_{0,x}\overline{v_0}\), which is measurable, is integrable on the lifted shell. This is (f).
- *Conclusion.* The implication of the first step gives
  `fam.HasWeakShellLeviModel J hK C eT T₀ R₀ vol u₀ v₀ data δ B₀`. Then
  `weakShellRemainderData_of_leviModel` applies with `IsRationalCovering C`, the maximality of
  `KM` (hypothesis 3 at `L = J`), `fam.IsTruncationHaarWeight hK vol`, the condition
  \(\alpha(T_0)\le R_0\), \(\delta\ge0\), the measurability of `u₀ x` and `v₀`, the pointwise
  bounds (hypothesis (g), in which \(\psi_x(g)=u_{0,x}[g]_J\) and \(\psi_\Phi(g)=v_0[g]_J\)) and
  the model, and gives `fam.HasWeakShellRemainderData hK C eT J T₀ R₀ vol u v data δ B₀`.

## Source

P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107,
[doi:10.1016/j.aim.2023.109107](https://doi.org/10.1016/j.aim.2023.109107): Definition 3.7
(journal p. 13); Lemma 3.8 (iv) (journal p. 14); the pairings \(p_P\) (journal p. 15); (4.3)
(journal p. 16); (7.1) (journal p. 22); \(T_{0,M_Q}\) (journal p. 23); Theorem 7.1 (journal
pp. 25–26); Lemma 7.2 (journal p. 26); (7.17), (7.18) and the integrals \(I_Q\), \(I^w_Q\)
(journal p. 27); (7.21), (7.22), (7.23) (journal p. 28); the induction hypothesis and
\(J_Q(T,\lambda)^Z\) (journal pp. 28–29); the remark before Lemma 7.10 (journal p. 33). The
descent of the weak constant terms to \(P_J(F)\backslash G(\mathbb A)^1\) and the deduction of
the shell integrability from the pointwise bounds are derived content of this module.
