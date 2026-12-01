# Levi slices of the square-integrable part of a weak constant term

In the proof of Lemma 7.2 (journal p. 29), Delorme first writes \(J_Q(T,\lambda)^Z\) as the
integral over \(\mathfrak a^{G,++}_Q(T+S,T)\times K\), in \((X,k)\), of the sum over the
standard parabolic subgroups \(R_1\) of \(M_Q\) of the regularized Levi pairings
\(r^T_{R_1}\bigl(([E(\lambda)^w_Q]_{M_Q,k})^w_{R_1},([\Phi^w_Q]_{M_Q,k})^w_{R_1}\bigr)^{X+Z}\).
For each \(R_1\) let \(P_1\subset Q\) be the standard parabolic subgroup of \(G\) with
\(P_1\cap M_Q=R_1\). "Using Lemma 3.8 (iv), the definition (7.9), for \(M_Q\) and \(R_1\), and
integrating over \(K\), one sees" that \(J_Q(T,\lambda)^Z\) is the sum over these \(P_1\) of
regularized integrals, over \(\mathfrak a^{G,++}_Q(T+S,T)+\mathfrak a^{M_Q}_{P_1\cap M_Q,-}(T)\),
of \(p_{P_1}(E(\lambda)^w_{P_1},\Phi^w_{P_1})(X+Z)\). In that formula \(p_{P_1}\) is the integrand
of the regularized face integrals; it is not itself a regularized pairing. The pairings
\(r^T_{R_1}\) are unfolded by (7.9) into regularized integrals of \(p_{R_1}\), and the integrands
\(p_{R_1}\), after integration over \(K\), are compared with \(p_{P_1}\). Three ingredients enter.

- *Lemma 3.8 (iv)* (journal p. 14, from the second assertion of (3.6)). The notation (3.5) is
  defined for arbitrary functions: with a generic standard parabolic subgroup \(P'\), for a
  function \(\varphi\) on \(G(\mathbb A)\) and \(k\in K\),
  \[
  \varphi_{M_{P'},k}(m)=e^{-\rho_{P'}(H_{P'}(m))}\varphi(mk),\qquad m\in M_{P'}(\mathbb A).
  \]
  Delorme states Lemma 3.8 for nested parabolics \(Q\subset P\); with his smaller parabolic
  renamed \(P_1\) and his larger one renamed \(Q\) (so \(P_1\subset Q\), \(R_1=P_1\cap M_Q\)),
  assertion (iv) reads: for a tempered automorphic form \(\varphi\) on
  \(G(F)\backslash G(\mathbb A)\) and \(k\in K\),
  \[
  (\varphi^w_{P_1})_{M_{P_1},k}=\bigl[\bigl((\varphi^w_Q)_{M_Q,k}\bigr)^w_{R_1}\bigr]_{M_{P_1},1}.
  \]
  The left side is the function
  \(m\mapsto e^{-\rho_{P_1}(H_{P_1}(m))}\varphi^w_{P_1}(mk)\) on \(M_{P_1}(\mathbb A)\), with the
  half-modulus of \(P_1\). On the right one first forms the function
  \(m'\mapsto e^{-\rho_Q(H_Q(m'))}\varphi^w_Q(m'k)\) on \(M_Q(\mathbb A)\), with the half-modulus
  of \(Q\); then takes its weak constant term along \(R_1\), again a function on
  \(M_Q(\mathbb A)\); and finally restricts that to \(M_{P_1}(\mathbb A)\) and multiplies by
  \(e^{-\rho_{R_1}(H_{P_1}(m))}\) (Delorme's \(e^{-\rho_{Q\cap M_P}(H_Q(m))}\)), the final
  normalization for \(R_1\).
- *The extended pairing* (journal p. 15, after (3.7)): for \(\varphi\in\mathcal A^2_P(G)\) and
  a tempered \(\psi\), \(p_P(\varphi,\psi)(X)=(\varphi,\psi)^X_P\) is the integral (3.7) of
  \(\varphi\,\overline\psi\) over \([M_P]^1\times K\) at the split point \(\exp_P X\),
  multiplied by \(e^{-2\rho_P(X)}\), where \([M_P]^1=M_P(F)\backslash M_P(\mathbb A)^1\). The
  display on journal p. 15 writes the domain without the rational quotient; the quotient is
  needed (for \(G=P=\mathrm{GL}_1\) over \(\mathbb Q\) the constant function \(1\) is normalized
  and square integrable, but its integral over the full norm-one ideles is infinite), and it is
  the convention of the full-group formula on \([G]^1\) and of the measure \(dm^1_Q\) on
  \([M_Q]^1\) in the integration formula (7.7) (journal p. 24). Here \(\mathcal A^2_P(G)\) is the
  subspace of the normalized
  forms \(\mathcal A^n_P(G)\) of journal pp. 9–10 (forms with
  \(\varphi(\exp X\,g)=e^{\rho_P(X)}\varphi(g)\) for \(X\in\mathfrak a_P\), the split-component
  normalization) of finite norm. The space \(\mathcal A^{temp,c}_P(G)\) is the subspace of the
  tempered forms \(\mathcal A^{temp}_P(G)\) cut out by the vanishing of the pairing:
  \(\psi\in\mathcal A^{temp}_P(G)\) with \(p_P(\varphi,\psi)=0\) for all
  \(\varphi\in\mathcal A^2_P(G)\), that is, with \((\varphi,\psi)^X_P=0\) at every point
  \(\exp_P X\) of the split component. Its elements need not be normalized. The sum
  \(\mathcal A^{temp,c}_P(G)\oplus\mathcal A^2_P(G)\) is direct, and for
  \(\varphi=\varphi_1+\varphi_2\) in that sum, with \(\varphi_1\in\mathcal A^{temp,c}_P(G)\) and
  \(\varphi_2\in\mathcal A^2_P(G)\), the extended pairing is
  \(p_P(\varphi,\psi)=p_P(\varphi_2,\psi)\).
- *The regularized pairing* (7.9) (journal p. 25): for \(\varphi=\varphi_1+\varphi_2\) in that
  direct sum and a parameter \(\lambda\), \(r^T_Q(\varphi_\lambda,\Psi)^Z\) is the regularized
  integral of \(e^{\lambda(X)}p_Q(\varphi,\Psi)(X)\). The extended pairing \(p_Q\) is applied to
  the form \(\varphi=\varphi_1+\varphi_2\) before the external twist, so only the normalized
  square-integrable summand \(\varphi_2\) is retained, and the character factor
  \(e^{\lambda(X)}\) of the twist \(\varphi_\lambda\) multiplies the pairing under the integral;
  the definition is extended linearly to finite sums of such twists. The pairings
  \(r^T_{R_1}\) above are of this kind, for \(M_Q\) and \(R_1\); the extended pairings
  \(p_{R_1}\) in their integrands and \(p_{P_1}\) in the resulting formula for \(J_Q\) are the
  pairings of the previous item.

So for a first argument \(\sum_\lambda(\varphi^\lambda_1+\varphi^\lambda_2)_\lambda\), with
\(\varphi^\lambda_1\in\mathcal A^{temp,c}\) and \(\varphi^\lambda_2\in\mathcal A^2\), the pairing
retains the finite sum of twists \(\sum_\lambda(\varphi^\lambda_2)_\lambda\). On the side of
\(M_Q\) this concerns \(((E(\lambda)^w_Q)_{M_Q,k})^w_{R_1}\) along \(R_1\), and on the side of
\(G\) it concerns \(E(\lambda)^w_{P_1}\) along \(P_1\). Lemma 3.8 (iv) identifies the two weak
constant terms; to compare the pairings one also needs that the restriction of the retained sum
of twists along \(P_1\) is the retained sum of twists along \(R_1\) of the restriction. This
module proves that identity for the Library's finite-twist formulation of these first arguments
(described under *Data and notation*), at the level of functions on all of
\(M_Q(\mathbb A)\), under an explicit hypothesis: the restriction of the remainder satisfies the
Lean orthogonality condition along \(R_1\). The module does not prove that hypothesis. The
restricted weak term of the larger parabolic is also assumed to be a given finite combination of
automorphic forms on \(M_Q(\mathbb A)\) whose weak constant terms along \(R_1\) have given
finite-twist decompositions; those decompositions are hypotheses as well.

In the Lean statement the larger parabolic is \(Q=P_J\), the smaller one \(P_1=P_I\) with
`I ≤ J`, and \(R_1\) is the standard parabolic of the intrinsic index \(L_I\) of the standard
parabolic family of \(M_J\).

## Data and notation

- `F` is a number field, `G` an affine group scheme over `Spec F`, locally of finite type, with
  affine structure morphism, and `fam` a standard parabolic family of `G` (its fields give the
  connected reductivity of `G`, the standard parabolics `P_I` with Levi factors `M_I`, unipotent
  radicals and relative simple roots, indexed by the standard indices `Idx`). `J` is a standard
  index and `M = fam.M J`.
- `rho : MatrixRepresentation G (Fin N)` is the matrix embedding defining the norms of
  automorphic forms; `hsmooth` is a smooth structure of relative dimension `d` on `G` and `hcalc`
  an adelic differential commutator for it. For \(M_J\), `rhoM` is the restriction of `rho` along
  \(M_J\to P_J\to G\), `hsM = fam.leviSmooth J` and `hcM` the commutator built from `hsM`.
- `K` is a subgroup of \(G(\mathbb A)\); `Kinf` is its inverse image in the infinite-place points
  \(G(\mathbb A_\infty)\), `KM` its inverse image in \(M_J(\mathbb A)\) and `KMinf` the inverse
  image of `KM` in \(M_J(\mathbb A_\infty)\).
- `low = fam.intrinsicStandardFamily J` is the standard parabolic family of \(M_J\). For `I ≤ J`
  (`hI`), \(L_I\) = `fam.intrinsicStandardIndex J I hI` is the standard index of `low` with the
  same simple roots as `I`; its standard parabolic is \(P_I\cap M_J\).
  `fam.intrinsicNestedParameterEquiv hI` identifies the complex character parameters of \(P_I\)
  with those of the parabolic of \(L_I\).
- `fam.IsWeakConstantTerm hsmooth Kinf rho I f E` says that `E` is the weak constant term
  \(f^w_{P_I}\) (Definition 3.7, journal p. 13): the sum of the terms with unitary exponents of a
  decomposition (3.2) of the constant term \(f_{P_I}\) into automorphic functions (for `Kinf`,
  `rho`, `hsmooth`) on \(U_I(\mathbb A)M_I(F)\backslash G(\mathbb A)\). `(low).IsWeakConstantTerm`
  is the same notion for \(M_J\), the family `low`, `KMinf`, `rhoM` and `hsM`.
  `(low).IsAutomorphicOn hsM KMinf rhoM (low).top E` says that `E` is an automorphic function on
  \(M_J(F)\backslash M_J(\mathbb A)\) for these data.
- `IsSquareIntegrableInducedForm` is the space \(\mathcal A^2_P(G)\): automorphic forms on
  \(U_P(\mathbb A)M_P(F)\backslash G(\mathbb A)\) that transform under the split component
  \(A_{M_P}\) by \(\delta_P^{1/2}\) and are square integrable on
  \(A_{M_P}U_P(\mathbb A)M_P(F)\backslash G(\mathbb A)\), written in Iwasawa coordinates.
- `hKI.parameterTwist φ λ` (for `hKI : IsIwasawaCompact (fam.p I) K`) is the twist
  \(\varphi_\lambda(g)=e^{\lambda(H_{P_I}(g))}\varphi(g)\) of journal p. 9, the height
  \(H_{P_I}(g)\) being read off an Iwasawa decomposition \(g=pk\), \(p\in P_I(\mathbb A)\),
  \(k\in K\).
- `fam.IsSquareIntegrableOrthogonal K hKc rho hsmooth hcalc I f` is the Library's form of the
  pairing condition of (3.7) (journal p. 15): for every \(\varphi\in\mathcal A^2_{P_I}(G)\) and
  every point \(x\) of the positive split component \(\mathfrak A_{P_I}\), the integrand
  \((k,q)\mapsto\varphi(x\,\dot q\,k)\overline{f(x\,\dot q\,k)}\) on
  \(K\times M_I(F)\backslash M_I(\mathbb A)^1\) is integrable for the product of the Haar
  probability measure of `K` and the quotient Haar measure, with integral zero; here \(\dot q\) =
  `Quotient.out q` is the chosen representative of `q`. Delorme imposes the vanishing of
  \(p_{P_I}(\varphi,f)\) within the tempered automorphic forms, where the integrals converge by
  (3.7), to define \(\mathcal A^{temp,c}_{P_I}(G)\). The Lean condition instead applies to an
  arbitrary function `f` and asks for integrability and vanishing at every point of the positive
  split component; for functions that are not left invariant under \(M_I(F)\) it depends on the
  chosen representatives. It does not say that `f` is tempered or automorphic.
- `fam.IsSquareIntegrableTwistDecomposition rho hsmooth hcalc hKI E s φ` says that
  `φ λ` lies in \(\mathcal A^2_{P_I}(G)\) for every `λ ∈ s` and that
  \(E-\sum_{\lambda\in s}(\varphi_\lambda)_\lambda\) satisfies `IsSquareIntegrableOrthogonal`.
  It is the Library's finite-twist formulation of the first arguments of (7.9)–(7.12) (journal
  p. 25): there the first argument is a finite sum of twists \(\varphi_\lambda\) with
  \(\varphi=\varphi_1+\varphi_2\) in \(\mathcal A^{temp,c}_{P_I}(G)\oplus\mathcal A^2_{P_I}(G)\)
  (journal p. 15; normalization is required of \(\varphi_2\), while \(\varphi_1\) ranges over
  tempered forms cut out by the vanishing of the pairing, which need not be normalized),
  \(p_{P_I}\) is applied to
  \(\varphi=\varphi_1+\varphi_2\) before the external twist and retains the normalized
  square-integrable summand \(\varphi_2\), and the character factor \(e^{\lambda(X)}\)
  multiplies the pairing under the regularized integral. In the Lean predicate the forms `φ λ`
  play the role of the retained square-integrable summands \(\varphi_2\), the twists
  \((\varphi_\lambda)_\lambda\) carry the character
  factors, and the remainder is required to satisfy only the Lean orthogonality condition above,
  as a whole rather than twist by twist. The predicate is not Delorme's p. 15 decomposition of
  `E` itself: a twist \((\varphi)_\lambda\) of a square-integrable form, even for unitary
  \(\lambda\), has the singleton presentation with zero remainder, although it need not lie in
  \(\mathcal A^{temp,c}_{P_I}(G)\oplus\mathcal A^2_{P_I}(G)\). The `low` versions are the same
  notions for \(M_J\), `KM`, `rhoM`, `hsM`, `hcM` and the index \(L_I\).
- `X` is the coordinate space `fam.relativeSimpleRoots J → ℝ`. For `y : X` and `k ∈ K`,
  `fam.normalizedRelativeLeviSlice y k f` is the function on \(M_J(\mathbb A)\) whose value at `m`
  is \(f(a_y\,m\,k)\) divided by the half-modulus of \(P_J\) at \(a_y m\), where \(a_y\) is the
  relative split point of \(P_J\) with coordinates `y`: Delorme's \(f_{M_J,k}\) of (3.5)
  evaluated at \(a_y m\).

## The statements

**`normalizedRelativeLeviSlice_finsetSum`, `normalizedRelativeLeviSlice_sub`.** For every
standard index `Q`, coordinate vector `y` and `k ∈ K`, the map
`fam.normalizedRelativeLeviSlice y k` takes a sum over a `Finset` to the sum of the slices, and a
difference to the difference of the slices.

**`IsIwasawaCompact.parameterTwist_smul`.** For `hK : IsIwasawaCompact p K`, a complex number
`c`, a function `f` and a parameter `λ`, `hK.parameterTwist (c • f) λ = c • hK.parameterTwist f λ`.

**`WeakShellSquareIntegrableSliceStatement fam J rho hsmooth hcalc`** (for a subgroup `K`,
implicit) says: assume

1. `K` is a maximal compact subgroup of \(G(\mathbb A)\) (`IsMaximalCompactSubgroup F G K`);
2. `K` has Iwasawa coverage for the minimal standard parabolic
   (`IsIwasawaCompact (fam.p fam.bot) K`: `K` is compact and \(P_0(\mathbb A)K=G(\mathbb A)\));
3. `rho` is a closed matrix embedding (`IsClosedSubgroup rho`);
4. `KM` is a maximal compact subgroup of \(M_J(\mathbb A)\) with Iwasawa coverage for the minimal
   parabolic of `low`;

and let `I ≤ J` (`hI`) with Iwasawa coverage `hKI : IsIwasawaCompact (fam.p I) K` and
`hKL : IsIwasawaCompact ((low).p L_I) KM`. Let `f : G(𝔸) → ℂ` be continuous and left invariant
under \(G(F)\), and let `ψ`, `EI` be functions with

5. `fam.IsWeakConstantTerm hsmooth Kinf rho J f ψ` and
   `fam.IsWeakConstantTerm hsmooth Kinf rho I f EI` (\(\psi=f^w_{P_J}\), \(E_I=f^w_{P_I}\));
6. `fam.IsSquareIntegrableTwistDecomposition rho hsmooth hcalc hKI EI s φ` for a finite set `s`
   of parameters of \(P_I\) and forms `φ`.

Let `Iu` be a finite type and `E ew : Iu → M(𝔸) → ℂ`, `t j` finite sets of parameters of the
parabolic of \(L_I\) and `φ' j` forms with

7. every `E j` automorphic on \(M_J(F)\backslash M_J(\mathbb A)\)
   (`(low).IsAutomorphicOn hsM KMinf rhoM (low).top (E j)`);
8. `(low).IsWeakConstantTerm hsM KMinf rhoM L_I (E j) (ew j)` for every `j`;
9. `(low).IsSquareIntegrableTwistDecomposition rhoM hsM hcM hKL (ew j) (t j) (φ' j)` for every
   `j`.

Then for all `y : X`, `k ∈ K` and `a : Iu → ℂ` such that

10. `fam.normalizedRelativeLeviSlice y k ψ = ∑ j, a j • E j` (as functions on all of
    \(M_J(\mathbb A)\)), and
11. the slice of the remainder, `fam.normalizedRelativeLeviSlice y k (EI - ∑ λ ∈ s,
    hKI.parameterTwist (φ λ) λ)`, satisfies `(low).IsSquareIntegrableOrthogonal KM ... L_I`,

one has, as functions on \(M_J(\mathbb A)\),
\[
\mathrm{slice}_{y,k}\Bigl(\sum_{\lambda\in s}(\varphi_\lambda)_\lambda\Bigr)
  =\sum_{j\in Iu}a_j\sum_{\mu\in t_j}(\varphi'_{j,\mu})_\mu .
\]
The theorem `weakShellSquareIntegrableSlice` proves this statement for every `K`.

In the application, hypothesis 10 with hypotheses 7–9 describes the restricted weak term
\((f^w_{P_J})_{M_J,k}\) and finite-twist decompositions along \(R_1\) of its weak constant term,
and the conclusion says that the slice of the sum of twists retained in the finite-twist
formulation along \(P_I\) is the sum of twists retained along \(R_1\). Hypotheses 6 and 9
impose the Lean orthogonality condition on the remainders of their own decompositions (of
\(E_I\) along \(P_I\), and of each `ew j` along \(R_1\)). Hypothesis 11 imposes in addition the
Lean orthogonality condition along \(R_1\) on the slice of the ambient remainder; it is not
membership of that slice in a space of tempered forms, and the module does not derive it from
hypothesis 6.

## The proof

Write \(S\) for `fam.normalizedRelativeLeviSlice y k`.

- *The weak term of the slice.* By `isWeakConstantTerm_sum_smul` (module
  `Langlands.Global.AdelicNormOneWeakLinearCombination`), hypotheses 7 and 8 give that
  \(\sum_j a_j\,ew_j\) is a weak constant term of \(\sum_j a_j E_j\) along \(L_I\); by hypothesis
  10 it is a weak constant term of \(S\psi\).
- *Lemma 3.8 (iv).* Unfold hypothesis 5 for `ψ`: \(\psi\) is the unitary part of a decomposition
  (3.2) \(f_{P_J}=\sum_{\lambda\in s'}c_\lambda\). Each \(c_\lambda\) is automorphic on the
  quotient of \(P_J\); by `constantTermAutomorphy` its constant term along \(P_I\) is automorphic
  on the quotient of \(P_I\), and `adelicNormalizedExponentDecompositionReduction` applied to the
  proved `parabolicHarishChandraFiniteness` gives it a decomposition (3.2). This uses
  hypotheses 1–3 and the connected reductivity of `G` from `fam`. Then
  `intrinsicWeakConstantTerm_of_nested_decompositions` (module
  `Langlands.Global.AdelicIntrinsicWeakConstantTerm`), the full outer-Levi form of nested weak
  transitivity under the supplied exponent decompositions, gives \(\sum_j a_j\,ew_j=S E_I\) as
  functions on all of \(M_J(\mathbb A)\). Delorme's formula in Lemma 3.8 (iv) ends with a further
  restriction to \(M_{P_1}(\mathbb A)\) and normalization; the module uses the identity before
  that step.
- *The slice of the twists.* By `normalizedRelativeLeviSlice_parameterTwist` (module
  `Langlands.Global.AdelicIntrinsicRelativeEisensteinSeries`) and
  `IsIwasawaCompact.parameterTwist_smul`, the slice of \((\varphi_\lambda)_\lambda\) is the twist,
  for `hKL` and the parameter `fam.intrinsicNestedParameterEquiv hI λ`, of
  \(c_\lambda\,S\varphi_\lambda\), where \(c_\lambda\) is the value of the character power \(\lambda\)
  at the lift `fam.liftedRelativeSplitPoint hI y` of \(a_y\) to the split component of \(P_I\).
  With `normalizedRelativeLeviSlice_finsetSum`, \(S\sum_{\lambda\in s}(\varphi_\lambda)_\lambda\)
  is the sum of these twists.
- *Square integrability.* By `nestedLeviSquareIntegrableInduction` (module
  `Langlands.Global.AdelicNestedLeviSquareIntegrableInduction`, using hypotheses 1, 3, 4 and
  `KM` maximal), every \(S\varphi_\lambda\) is a square-integrable form along \(L_I\); since these
  forms make up the submodule `squareIntegrableInducedForms`, so are \(c_\lambda\,S\varphi_\lambda\)
  and \(a_j\,\varphi'_{j,\mu}\).
- *Two orthogonal remainders.* \(SE_I-\sum_{\lambda}\) (twists of \(c_\lambda S\varphi_\lambda\))
  is \(S(E_I-\sum_\lambda(\varphi_\lambda)_\lambda)\) by `normalizedRelativeLeviSlice_sub`, which is
  orthogonal by hypothesis 11. And \(SE_I-\sum_{j,\mu}(a_j\varphi'_{j,\mu})_\mu
  =\sum_j a_j\bigl(ew_j-\sum_{\mu\in t_j}(\varphi'_{j,\mu})_\mu\bigr)\), a combination of the
  orthogonal remainders of hypothesis 9, hence orthogonal, the orthogonal functions forming the
  submodule `squareIntegrableOrthogonalSubmodule`.
- *Uniqueness.* `squareIntegrableTwistPart_eq` (module
  `Langlands.Global.AdelicSquareIntegrableTwistUniqueness`) says that two finite sums of twists of
  square-integrable forms whose differences with the same function are orthogonal coincide.
  Applied to \(SE_I\), the sum over `s` and the sum over the pairs \((j,\mu)\), it gives the
  conclusion after regrouping the second sum over `j` and pulling the scalars \(a_j\) out of the
  twists.

## Source

P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107:
(3.2) (journal p. 10); the twists \(\varphi_\lambda\) (journal p. 9); Definition 3.7 (journal p. 13);
(3.5), (3.6) and Lemma 3.8 (iv) (journal p. 14); the pairing \((\varphi,\psi)^X_P\), the space
\(\mathcal A^{temp,c}_P(G)\), the direct sum with \(\mathcal A^2_P(G)\) and the extended pairing
\(p_P\) (journal p. 15); the integration formula (7.7) and the measure \(dm^1_Q\) on \([M_Q]^1\)
(journal p. 24); (7.9) (journal p. 25); the proof of Lemma 7.2, "Using Lemma 3.8 (iv), the
definition (7.9), for \(M_Q\) and \(R_1\), and integrating over \(K\)" (journal p. 29).
