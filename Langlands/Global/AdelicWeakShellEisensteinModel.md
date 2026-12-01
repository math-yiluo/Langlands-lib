# The Levi-level model of a shell for an Eisenstein series and a test form

In the proof of Lemma 7.2 (journal p. 26), Delorme writes the integral of the weak constant terms
\(E(\lambda)^w_Q\) and \(\Phi^w_Q\) over the shell of a proper standard parabolic \(Q\) as an
integral over \(\mathfrak a_Q^{G,++}(T+S,T)\times K\) of truncated pairings
\(\Omega^T_{P_0\cap M_Q}\) of the normalized restrictions \([E(\lambda)^w_Q]_{M_Q,k}\) and
\([\Phi^w_Q]_{M_Q,k}\) (journal pp. 28–29). "Recall that by induction hypothesis, Theorem 7.1 is
true for \(M_Q\) if \(Q\neq G\)": using \(K\)-finiteness, the difference with the same expression
in which \(\Omega^T_{P_0\cap M_Q}\) is replaced by the regularized pairing
\(\omega^T_{P_0\cap M_Q}\), denoted \(J_Q(T,\lambda)^Z\), is bounded by a function of type (7.21).
Then, "using Lemma 3.8 (iv), the definition (7.9), for \(M_Q\) and \(R_1\), and integrating over
\(K\)", \(J_Q(T,\lambda)^Z\) is a sum over the standard parabolics \(P_1\subseteq Q\) of
regularized integrals of the exponential polynomials \(p_{P_1}(E(\lambda)^w_{P_1},\Phi^w_{P_1})\)
(journal p. 29).

The module `Langlands.Global.AdelicWeakShellLeviModel` states the outcome of these steps for one
shell as the predicate `HasWeakShellLeviModel`: a Levi-level model that approximates the inner
Levi integrals uniformly with exponential decay in the cutoff, and whose integral, with the Haar
weight of the shell, is the sum of the weighted relative face integrals. This module proves that
predicate for the Eisenstein series \(E(\lambda)=E(\varphi,\lambda)\) of a square-integrable
inducing form at imaginary parameters \(\lambda\) and a test form \(\Phi\), with \(Q=P_J\), by
combining the following Library statements:

- `weakShellEisensteinSurjectiveSlice` (module
  `Langlands.Global.AdelicWeakShellEisensteinSurjectiveSlice`): the normalized slice of the weak
  constant term of \(E(\lambda)\) along \(P_J\) is a finite combination of continued Eisenstein
  series of \(M_J\) at parameters given by surjective linear maps of \(\lambda\);
- `weakShellTestSlice` (module `Langlands.Global.AdelicWeakShellTestSlice`): the same for the
  weak constant term of \(\Phi\), with finitely many automorphic forms of \(M_J\) whose weak
  constant terms reproduce, at the norm-one points, the slices of the weak constant terms of
  \(\Phi\) along all \(P_I\subseteq P_J\);
- `lowerInductionComparisons` (module `Langlands.Global.AdelicLowerInductionEstimate`): Theorem
  7.1 for \(M_J\), assumed in the form `TruncationEstimateAtStatement`, gives for the finitely
  many pairs of a lower Eisenstein family and a lower test form the comparison of the truncated
  with the regularized pairing, uniformly on bounded sets of generic parameters;
- `eisensteinHolomorphyAutomorphy` (module `Langlands.Global.AdelicEisensteinHolomorphicGrowthLift`)
  with `eisensteinMeromorphicContinuation` (module
  `Langlands.Global.AdelicEisensteinContinuationProof`): the continued Eisenstein series of `G`
  and of \(M_J\) are automorphic at every point of their domains of holomorphy, in particular at
  the imaginary parameters used here;
- `weakShellAveragingOfSlices` (module `Langlands.Global.AdelicWeakShellAveragingAssembly`): the
  averaging identity that stands for Lemma 3.8 (iv) with the integration over \(K\);
- `weakShellLeviModel_of_factorDecomposition` (module
  `Langlands.Global.AdelicWeakShellFactorDecomposition`): the predicate `HasWeakShellLeviModel`
  from factor decompositions, the averaging identity and the lower comparisons.

The statement is conditional. It assumes `IntertwiningSquareIntegrableExpansionStatement`,
`EisensteinWeakBruhatConstantTermStatement` (Delorme (4.3), journal p. 16) and
`EisensteinImaginaryContinuationStatement` as hypotheses, as `weakShellEisensteinSurjectiveSlice`
does, and
it assumes the truncation estimate for \(M_J\) (the induction hypothesis). For the parameters of
a bounded set \(B_0\) it moreover assumes that the given ambient data are weak pairing expansions
and regular, that the sliced remainders of the finite-twist decompositions of the weak constant
terms of \(E(\lambda)\) are orthogonal along the lower indices, and that the product of the weak
constant terms is integrable on the lifted shells. The automorphy of the continued Eisenstein
series is not a hypothesis: it is proved by the Library theorems named above. The set of good
parameters that the statement produces is open and dense.

## Data and notation

The notation is that of the pages of `Langlands.Global.AdelicWeakShellLeviModel`,
`Langlands.Global.AdelicWeakShellFactorDecomposition` and
`Langlands.Global.AdelicWeakShellAveragingAssembly`. In brief:

- `F` is a number field, `G` an affine group scheme over `Spec F` whose structure morphism is
  affine and locally of finite type, and `fam` a standard parabolic family of `G`; its fields
  give the connected reductivity of `G`, the maximal split torus `fam.T`, the relative roots and
  coroots, and the standard parabolics \(P_I\) = `fam.p I` with Levi factors \(M_I\) = `fam.M I`,
  indexed by the standard indices `Idx`. `J` is a standard index, \(M=M_J\), and
  `low = fam.intrinsicStandardFamily J` is the standard parabolic family of \(M_J\), with
  standard indices `L` (type `IdxL`) and parabolics \(P^M_L\) = `(low).P L`. For `I ≤ J`,
  \(L_I\) = `fam.intrinsicStandardIndex J I hI` is the index of `low` with the simple roots of
  `I`.
- `rho : MatrixRepresentation G (Fin N)` is a matrix representation, `hsmooth` a smooth structure
  of relative dimension `d` on `G` and `hcalc` an adelic differential commutator for it. On
  \(M_J\) the module uses `rhoM` (the restriction of `rho` along \(M_J\to P_J\to G\)),
  `hsM = fam.leviSmooth J` and the commutator `hcM` built from `hsM`.
- `K` is a subgroup of \(G(\mathbb A)\) with `hK : IsIwasawaCompact (fam.p fam.bot) K` (`K` is
  compact and \(P_0(\mathbb A)K=G(\mathbb A)\) for the minimal standard parabolic \(P_0\));
  `Kinf` is its inverse image in \(G(\mathbb A_\infty)\), `KM` its inverse image in
  \(M_J(\mathbb A)\) and `KMinf` the inverse image of `KM` in \(M_J(\mathbb A_\infty)\).
  `C` is a choice of compact factors of `G` for the minimal parabolic; the statement puts no
  condition on `C`, which enters only through the lifted shells and `HasWeakShellLeviModel`.
- `fam.IsTruncationHaarWeight hK vol` (module `Langlands.Global.AdelicTruncationHaarWeight`) says
  that `vol I > 0` and that the relative coroot coordinates carry `vol I` times the relative
  coroot product measure to the Haar measure of \(G(\mathbb A)^1\), for every standard index `I`
  (Delorme's Haar constants); `(low).IsTruncationHaarWeight hKM volM` is the same for \(M_J\).
- `cutoff = fam.intrinsicLeviTruncationParameter J` projects `V fam.T` onto the coroot span of
  \(M_J\); it maps \(T_0\) to \(T_{0,M_Q}=T_0-T_{0,Q}\) (journal p. 23).
  `(low).TruncationEstimateAtStatement hKM CM T₁ volM` (module
  `Langlands.Global.AdelicCompactTruncationEstimateReduction`) is the conclusion of Theorem 7.1
  for \(M_J\) with the compact subgroup `KM`, compact factors `CM`, base point `T₁` and weights
  `volM`.
- `X` is the coordinate space `fam.relativeSimpleRoots J → ℝ`. For `y : X`, `k ∈ K` and a
  function `f` on \(G(\mathbb A)\), `fam.normalizedRelativeLeviSlice y k f` is the function
  \(m\mapsto\delta_{P_J}^{1/2}(a_y m)^{-1}f(a_y\,m\,k)\) on \(M_J(\mathbb A)\), where \(a_y\) is
  the relative split point of \(P_J\) with coordinates `y`; at `y = 0` it is Delorme's
  \([f]_{M_Q,k}\) of (3.5) (journal p. 14).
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
  decomposition (3.2) (journal p. 10) of the constant term of \(f\) along \(P_I\).
- `Y` is the quotient \(P_J(F)\backslash G(\mathbb A)^1\) (by
  `parabolicRationalNormOneSubgroup (fam.p J)`) with quotient map `LeftCosetSpace.mk` and quotient
  Haar measure `dY`; `fam.presentedCharacteristicShellLift J hK C T₀ T S` is the lifted shell of
  `J` in `Y` between the cutoffs `T` and `T + S`.
- `eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)` is a choice of real coordinates; `fam.truncationSector eT δ`
  is the set of `t` with `eT.symm t` in the coroot span and \(\alpha(\mathrm{eT}^{-1}t)\ge
  \delta\lVert t\rVert\) for every simple relative root; `fam.IsRegularTruncationParameter R₀ T`
  says that `T` is in the coroot span with \(\alpha(T)\ge R_0\) for every simple relative root.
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
- `fam.HasWeakShellLeviModel J hK C eT T₀ R₀ vol u₀ v₀ data δ B₀` is the predicate of the module
  `Langlands.Global.AdelicWeakShellLeviModel`: radical invariance of `u₀ x` and `v₀` in the shell
  coordinates, and a model \(\omega\) with constants \(B_\omega\ge0\), \(\varepsilon>0\) such that
  for every \(x\in B_0\) and all admissible cutoffs the product \(u_{0,x}\overline{v_0}\) is
  integrable on the lifted shell, \(\omega\) has the stated integrability, the inner Levi
  integrals of \(u_{0,x}\overline{v_0}\) differ from \(\omega\) by at most
  \(B_\omega e^{-\varepsilon\lVert t\rVert}\), and \(\mathrm{vol}(J)\) times the integral of
  \(\omega\) over \(K\) and the split shell equals \(\sum_{I\le J}\mathrm{vol}(I)A^x_{I,J}(T,S)\),
  with the relative face integrals \(A^x_{I,J}\) of `data x I`.

## The statement

**`WeakShellLeviModelOfEisensteinStatement fam J hK C rho hsmooth hcalc`** says: assume

1. `IntertwiningSquareIntegrableExpansionStatement`, `EisensteinWeakBruhatConstantTermStatement`
   and `EisensteinImaginaryContinuationStatement`, each for all its data;
2. `0 < N` and `IsClosedSubgroup rho` (a closed matrix embedding);
3. `IsMaximalCompactSubgroup F G K`, and for every standard index `L` of `fam` the inverse image
   of `K` in \(M_L(\mathbb A)\) is a maximal compact subgroup of \(M_L(\mathbb A)\);
4. `J` is nonempty (`J.val.Nonempty`);
5. `hKM : IsIwasawaCompact ((low).p (low).bot) KM`, and `CM` compact factors of `low` with the
   rational covering property `IsRationalCovering CM` ((7.1), journal p. 22, for \(M_J\));
6. `vol` and `volM` with `fam.IsTruncationHaarWeight hK vol` and
   `(low).IsTruncationHaarWeight hKM volM`;
7. `T₀ : V fam.T` with `(low).TruncationEstimateAtStatement hKM CM (cutoff T₀) volM` (Theorem 7.1
   for \(M_J\) at the lower cutoff \(T_{0,M_Q}\));
8. `sc : Idx → ℝ≥0` such that, for every `I ≤ J`, `normOnePointsIso (fam.intrinsicNestedLeviIso J
   I hI)` carries the Haar measure of the norm-one points of the Levi factor of \(L_I\) to `sc I`
   times the Haar measure of the norm-one points of \(M_I\);
9. a standard index `P` and \(\varphi\) with `IsSquareIntegrableInducedForm K hK.isCompact rho
   hsmooth hcalc (fam.p P) (fam.iU P) (fam.l P) φ`, and `hKP : IsIwasawaCompact (fam.p P) K`;
10. a root presentation `r` of \(P\) with its Levi and split component in the family, whose
    maximal split torus is a subgroup (`Mono`), whose relative Weyl group is finite (`Fintype`)
    and whose split component maps injectively to that torus (`Mono`), together with `hA`, `hT`:
    the split component of `P` and the torus of `r` are split tori;
11. `E : ComplexCharacterParameter F (fam.P P) → G(𝔸) → ℂ` and a set `DE` of parameters such
    that `DE` contains every imaginary parameter, every \(\lambda\mapsto E(\lambda)(g)\) is
    meromorphic in coordinates with domain `DE`, and there is \(R\) with
    \(E(\lambda)=E(\varphi,\lambda)\) (`hKP.eisensteinSeries φ λ`) for every `r`-regular
    \(\lambda\) beyond \(R\);
12. a real-linear isomorphism `eI : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P P)`, and for
    every index `L` of `low` a real-linear isomorphism `eL L` from `Fin (nL L) → ℝ` to the real
    parameters of \(P^M_L\) and a complex-linear isomorphism `ecL L` from `Fin (nL L) → ℂ` to its
    complex parameters, with `ecL L (fun i => z i * I) = imaginaryParameter (eL L z)` for all
    `z`;
13. `eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)` and a real-linear isomorphism from the real character dual of
    the top parabolic of `low` to `Fin nZ → ℝ` (used only to apply `lowerInductionComparisons`);
14. `Φ ψΦ : G(𝔸) → ℂ` with `IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ` and
    `fam.IsWeakConstantTerm hsmooth Kinf rho J Φ ψΦ` (\(\psi_\Phi=\Phi^w_{P_J}\)).

Then there are functions `ψ : (Fin n → ℝ) → G(𝔸) → ℂ`, a set `Good` of parameters and a real
number `Rl` such that `Good` is open and dense in \(\mathbb R^n\), `ψ x` is a weak constant term of
\(E(i\,\mathrm{eI}(x))\) along \(P_J\) for every `x`
(`fam.IsWeakConstantTerm hsmooth Kinf rho J (E (imaginaryParameter F (fam.P P) (eI x))) (ψ x)`),
and the following holds. Let \(R_0\ge\) `Rl`, \(\delta>0\), let \(B_0\subseteq\) `Good` be
bounded, let `u₀ : (Fin n → ℝ) → Y → ℂ`, `v₀ : Y → ℂ` and
`data : (Fin n → ℝ) → ∀ I, fam.UnitaryPairingExpansion I` be such that

- (a) `u₀ x` descends from `ψ x`: \(u_{0,x}(P_J(F)h)=\psi_x(h)\) for every `x` and every
  \(h\in G(\mathbb A)^1\);
- (b) `v₀` descends from `ψΦ`: \(v_0(P_J(F)h)=\psi_\Phi(h)\) for every \(h\in G(\mathbb A)^1\);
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
- (f) for every \(x\in B_0\) and all `t`, `s` in `fam.truncationSector eT δ` with `eT.symm t`
  regular above \(R_0\) and \(\lVert s\rVert\le\lVert t\rVert\), the product
  \(u_{0,x}\overline{v_0}\) is integrable for `dY` on
  `fam.presentedCharacteristicShellLift J hK C T₀ (eT.symm t) (eT.symm s)`.

Then `fam.HasWeakShellLeviModel J hK C eT T₀ R₀ vol u₀ v₀ data δ B₀`. The theorem
`weakShellLeviModelOfEisenstein` proves `WeakShellLeviModelOfEisensteinStatement fam J hK C rho
hsmooth hcalc`.

`ψ`, `Good` and `Rl` are chosen before \(R_0\), \(\delta\), \(B_0\), `u₀`, `v₀` and `data`; they
depend on \(\varphi\), `E`, \(\Phi\), \(\psi_\Phi\) and the coordinates. The statement does not
assert that functions `u₀`, `v₀` or data with (a)–(f) exist.

*Relation to the source.* Delorme states Lemma 7.2 for a bounded subset \(\Lambda\) of the set
\(H_c\) of imaginary parameters where the summands of \(\omega^T_{P_0}(E(\lambda),\Phi)\) are
analytic, which contains the complement of finitely many hyperplanes (Theorem 7.1 (i), journal
p. 25). Here the parameters are \(\lambda=i\,\mathrm{eI}(x)\) with \(x\in B_0\), and `Good` is
the intersection, over the pairs \(p=(j,l)\), of the preimages under the linear maps `yL j` of
the sets of lower parameters on which `lowerInductionComparisons` provides its expansions. Those
sets are open and dense, and the `yL j` are surjective, so `Good` is open and dense; the
statement asserts these two properties of `Good` and does not relate it to \(H_c\) otherwise.
Since `Good` is chosen before \(B_0\), a consumer can apply the statement to every bounded subset
of the dense open set `Good`. Hypotheses (c) and (d) say that `data x` describes the exponential
polynomials \(p_{P_I}(E(\lambda)^w_{P_I},\Phi^w_{P_I})\) in the finite-twist formulation, with
nonzero coroot values. Hypothesis (e) is the orthogonality condition required by
`weakShellAveragingOfSlices` (its hypothesis 13); Delorme does not state it separately, and the
module does not prove it. Hypothesis (f) is the lifted-shell integrability required by
`HasWeakShellLeviModel`. The pointwise bounds of type (7.17), (7.18) (journal p. 27) are not part
of this statement; the module `Langlands.Global.AdelicWeakShellLeviModel` combines them with
`HasWeakShellLeviModel`. The module proves no analytic fact about Eisenstein series beyond the
Library theorems it applies and its Lean hypotheses.

## The proof

- *Preliminaries.* `eisensteinMeromorphicContinuation` (module
  `Langlands.Global.AdelicEisensteinContinuationProof`) proves
  `EisensteinMeromorphicContinuationStatement` (at universe level `0`), and
  `fam.isClosedSubgroup_leviRestrict` gives `IsClosedSubgroup rhoM`.
- *Eisenstein side.* `weakShellEisensteinSurjectiveSlice` with hypothesis 1, `IsClosedSubgroup rho`,
  hypothesis 3, `hKM` and hypotheses 9–12 gives a finite type
  `Iu` and, for \(j\in\) `Iu`, an index `PL j` of `low`, a square-integrable inducing form
  `φL j`, a continued Eisenstein family `EL j` with domain `DL j` containing the imaginary
  parameters, a surjective continuous linear map `yL j`, coefficients `α` and the weak constant terms
  `ψ x`, with the full slice identity
  `fam.normalizedRelativeLeviSlice y k (ψ x) = ∑ j, α x j y k • EL j (ecL (PL j) (i (yL j x)))`
  on \(M_J(\mathbb A)\), continuity of the coefficients on `X × K`, their boundedness on bounded
  parameter sets, and, for every `u₀ x` with (a), radical invariance and the factor decomposition
  of `u₀ x` at the shell coordinates.
- *Test side.* `weakShellTestSlice` with hypothesis 2, the maximality of `K` and of `KM`, `hKM`
  and hypothesis 14 gives \(t\), coefficients `β l`
  and lower forms `Φl l` (\(l<t\)). They are padded to the index type `Option (Fin t)` by a zero
  coefficient and the zero form, so that the index type is nonempty, as
  `weakShellAveragingOfSlices` requires. The zero function is a logarithmically
  square-integrable automorphic form on \(M_J\) (a private lemma, from `isAutomorphicOn_zero` and
  `isAutomorphicOn_top_iff`), and the zero function is a weak constant term of the zero function
  along every index of `low` (`isWeakConstantTerm_sum_smul` with the empty sum).
- *Lower comparisons.* `lowerInductionComparisons` with `hKM`, `CM`, `volM`, hypothesis 7,
  `IsClosedSubgroup rhoM`, the forms `φL j`, the
  padded test forms, the families `EL j` and the coordinates `eL (PL j)`, `ecL (PL j)`, `eT` gives
  thresholds `R p`, lower expansions `expansion p y z` and open dense sets `generic p` of lower
  parameters for the pairs \(p\in\) `Iu × Option (Fin t)`, with the expansions and their
  regularity on `generic p` and the uniform comparison on bounded sets.
- *Good parameters.* `Good` is the intersection over the finitely many pairs of
  \((\mathrm{yL}_{p_1})^{-1}(\mathrm{generic}\ p)\), open since each `yL j` is continuous. Each
  preimage is also dense: a surjective linear map between finite-dimensional real spaces is open
  (`LinearMap.isOpenMap_of_finiteDimensional`), and the preimage of a dense set under an open
  map is dense (`Dense.preimage`). A finite intersection of open dense sets in the complete
  metric space \(\mathbb R^n\) is dense (`dense_iInter_of_isOpen`), so `Good` is dense. Finally
  `Rl` is \(\sum_p\lvert R\,p\rvert\), so that \(R\,p\le R_0\) for every pair when
  \(\mathrm{Rl}\le R_0\). For \(x\in B_0\) the lower data of the pair \(p\) are
  `expansion p (yL p.1 x) 1`.
- *Automorphy.* `eisensteinHolomorphyAutomorphy` applied to `E` at \(i\,\mathrm{eI}(x)\in\) `DE`
  shows that \(E(i\,\mathrm{eI}(x))\) is automorphic on \(G(F)\backslash G(\mathbb A)\), in
  particular continuous and left invariant under \(G(F)\). Applied to `EL j` for \(M_J\) at
  `ecL (PL j) (i (yL j x))`, which equals `imaginaryParameter (eL (PL j) (yL j x))` and therefore
  lies in `DL j`, it shows that the lower Eisenstein series is automorphic on
  \(M_J(F)\backslash M_J(\mathbb A)\) (converted by `isAutomorphicOn_top_iff`).
- *Averaging.* For \(x\in B_0\), `weakShellAveragingOfSlices` with `IsClosedSubgroup rho`, the
  maximality of `K` and of `KM`, `hKM`, hypothesis 8 and the
  data above (\(f=E(i\,\mathrm{eI}(x))\), the test form \(\Phi\), the weak constant term
  `ψ x`, `data x`, the coefficients `α x` and the padded `β`, the lower Eisenstein series and the
  padded test forms, the lower data, hypothesis (c), the full slice identity, the level-`I`
  clause of the test side, the lower expansions on the generic sets and hypothesis (e)) gives
  the averaging identity for every `I ≤ J`, `y` and `c'`.
- *Assembly.* `weakShellLeviModel_of_factorDecomposition` with hypotheses 3, 4, 5, 6, 8, the
  radical invariance and factor decompositions of `u₀ x` (from the Eisenstein side and (a)) and
  of `v₀` (from the test side and (b); the zero term contributes nothing), the regularity (d)
  and the regularity of the lower data on the generic sets, measurability of the coefficients
  (from continuity), the coefficient bounds (the bound of `α` on \(B_0\) with exponent `0`, the
  polynomial bound of `β`, which the zero coefficient also satisfies), the averaging identity,
  hypothesis (f), and the uniform lower comparisons of `lowerInductionComparisons` at the linear
  maps `yL j`, \(R_0\) and \(B_0\), gives `HasWeakShellLeviModel`.

## Source

P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107,
[doi:10.1016/j.aim.2023.109107](https://doi.org/10.1016/j.aim.2023.109107): Definition 3.7
(journal p. 13); (3.5) and Lemma 3.8 (iv) (journal p. 14); the pairings \(p_P\) (journal p. 15);
(4.3) (journal p. 16); (7.1) (journal p. 22); \(T_{0,M_Q}\) (journal p. 23); Theorem 7.1 and
(7.9) (journal p. 25); Lemma 7.2 (journal p. 26); (7.17), (7.18) (journal p. 27); the proof of
Lemma 7.2 with (7.23), the induction hypothesis, \(K\)-finiteness and the expression of
\(J_Q(T,\lambda)^Z\) (journal pp. 28–29); the remark before Lemma 7.10 (journal p. 33). The
combination of the steps into one statement, the set of good parameters and the padding of the
test side are derived content of this module.
