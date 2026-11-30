# Continuation of the lower Eisenstein expansion of a full-source Bruhat summand

Let \(F\) be a number field and \(G\) a group scheme over \(F\) whose structure morphism is affine and locally of finite type and whose total space is affine. Let `fam` be a standard parabolic family of \(G\); it carries the connected reductivity of \(G\). Let \(K\) be a subgroup of the adelic points of \(G\). Let `b` be standard Bruhat constant term data for standard indices \(I\) and \(Q\), and let `w` be a full-source index of `b`: the source intersection of that Bruhat piece is the inducing parabolic \(P_I\) itself. Write \(J\) for the target index of `w`, a standard index below \(Q\), \(M_Q\) for the standard Levi of \(Q\), \(K_M\) for the inverse image of \(K\) in the adelic points of \(M_Q\), and \(L\) for the index `intrinsicStandardIndex Q J` of the intrinsic standard family of \(M_Q\); its parabolic is \(P_J\cap M_Q\).

The module `AdelicFullSourceBruhatSummandLowerExpansion` writes, on a region of regular parameters, every normalized slice on \(M_Q\) of a full-source Bruhat summand as a finite combination of Eisenstein series of \(M_Q\) of fixed square-integrable inducing forms, assuming the finite expansion of intertwining operators on square-integrable inducing forms. This module has one statement, `FullSourceBruhatSummandLowerContinuationStatement`, and its proof `fullSourceBruhatSummandLowerContinuation`. Under the same assumption, the statement gives one set of fixed forms and coefficients for which that regular-region expansion holds and for which the same identity holds, at every parameter of a common domain of holomorphy, between any meromorphic family that agrees with the summand on a regular region and any meromorphic families that agree with the lower Eisenstein series on regular regions. The existence of such meromorphic families is a hypothesis of that last clause, not a conclusion.

## Notation

- \(s\lambda\) is `transportedParameter` of `w` applied to a complex parameter \(\lambda\) of \(P_I\); it is a parameter of \(P_J\).
- \(\mu(\lambda)\) is the image of \(s\lambda\) under `intrinsicNestedParameterEquiv`, the restriction of parameters of \(P_J\) to the parabolic of index \(L\) in \(M_Q\). The map \(\lambda\mapsto\mu(\lambda)\) is complex linear.
- \(a_x\) is `liftedRelativeSplitPoint`, the lift to \(P_J\) of the relative split point of \(Q\) with coordinate \(x\).
- \(f_{x,k}\) is the normalized slice `normalizedRelativeLeviSlice x k` of a function \(f\) on the adelic points of \(G\): the function \(m\mapsto\delta_Q^{-1/2}(b_x m)\,f(b_x\,m\,k)\) on the adelic points of \(M_Q\), with \(b_x\) the relative split point of \(Q\) with coordinate \(x\) and \(k\in K\).
- \(E^{M_Q}\) is `IsIwasawaCompact.eisensteinSeries` for `hL`, the unconditional sum of the terms `eisensteinTerm`; it is zero where the family of terms is not summable.
- Regularity is `ParabolicRootPresentation.IsRegularParameter`: a parameter is \(R\)-regular when the positive definite form of the presentation, evaluated on the restriction of its real part to the split component and on a root of the split component in the unipotent radical, exceeds \(R\) for every such root. For parameters of \(P_I\) the presentation is `r`. For parameters of the parabolic of index \(L\) it is the presentation that the intrinsic standard family of \(M_Q\) gives for the index \(L\), with the split component of that index and the maximal split torus of the family.
- A scalar function on a complex vector space is meromorphic in linear coordinates with domain of holomorphy \(U\) (`IsMeromorphicInCoordinatesOn`) when the space is finite dimensional and, in every linear chart \(\mathbb C^n\simeq X\), the function is meromorphic with domain of holomorphy the preimage of \(U\).

## The statement

`FullSourceBruhatSummandLowerContinuationStatement` has the following parameters.

- `r`: a root presentation `ParabolicRootPresentation` of the source parabolic \(P_I\) with its Levi and split component in the family. It is arbitrary; it need not be the presentation that the family itself gives. Its maximal split torus is a subgroup (`Mono`), its relative Weyl group is finite (`Fintype`) and its split component maps injectively to that torus (`Mono`); these three are instance hypotheses.
- `hA`, `hTr`: the split component of \(I\) and the maximal split torus of `r` are split tori.
- `hKmin`: \(K\) is an Iwasawa compact for the minimal standard parabolic. The definition of the Bruhat summand `summand` uses it.
- `hL`: \(K_M\) is an Iwasawa compact for the parabolic of index \(L\) of the intrinsic standard family of \(M_Q\).
- `rho`: a matrix representation of \(G\); `hsmooth`: smoothness of \(G\) of some relative dimension; `hcalc`: the adelic differential commutator data for \(G\). These define the automorphic forms on \(G\). On \(M_Q\) the corresponding data are the restriction of `rho` to \(M_Q\), the smoothness of the Levi given by the family, and the commutator data that smoothness provides.

The statement is the following implication. Assume

1. `IntertwiningSquareIntegrableExpansionStatement`, the finite expansion of intertwining operators on square-integrable inducing forms, for all its data;
2. \(K\) is a maximal compact subgroup of the adelic points of \(G\) (`IsMaximalCompactSubgroup`);
3. \(K_M\) is a maximal compact subgroup of the adelic points of \(M_Q\);
4. \(K_M\) is an Iwasawa compact for the minimal parabolic of the intrinsic standard family of \(M_Q\);
5. `rho` is a closed embedding (`IsClosedSubgroup rho`);
6. \(\varphi\) is a square-integrable inducing form of \(P_I\) (`IsSquareIntegrableInducedForm` for \(K\), `rho`, `hsmooth`, `hcalc` and the radical and Levi of \(P_I\)).

Then there are a finite type \(\kappa\), functions \(v_a\) on the adelic points of \(M_Q\), functions \(\mathrm{coeff}_a\) on the complex parameters of \(P_I\) and functions \(c_a\) on \(K\), for \(a\in\kappa\), a set \(D\) of complex parameters of \(P_I\), and real numbers \(C\), \(R\), \(R_L\), with the following properties.

**Fixed data.**

- Every \(v_a\) is a square-integrable inducing form of the parabolic of index \(L\) in \(M_Q\), for \(K_M\) and the restricted data.
- \(D\) contains every imaginary parameter of \(P_I\).
- Every \(\mathrm{coeff}_a\) is meromorphic in linear coordinates with domain of holomorphy \(D\).
- Every \(c_a\) is continuous on \(K\), and \(|c_a(k)|\le C\) for all \(a\) and \(k\).

**Regular region.**

- For every complex parameter \(\mu\) of the parabolic of index \(L\) that is \(R_L\)-regular, every \(a\) and every adelic point \(m\) of \(M_Q\), the family of terms of the Eisenstein series of \(v_a\) at \(\mu\) and \(m\) is summable.
- For every complex parameter \(\lambda\) of \(P_I\) that is \(R\)-regular for `r` and such that \(\mu(\lambda)\) is \(R_L\)-regular, every relative split coordinate \(x\) of \(Q\), every \(k\in K\) and every adelic point \(m\) of \(M_Q\),
  \[
    \bigl(\texttt{summand}(w,\varphi,\lambda)\bigr)_{x,k}(m)
    = \texttt{parameterPower}\bigl(s\lambda,\ a_x\bigr)\cdot
      \sum_{a\in\kappa}\mathrm{coeff}_a(\lambda)\,c_a(k)\,E^{M_Q}\bigl(m,\ v_a,\ \mu(\lambda)\bigr).
  \]

These two properties are the conclusion of `FullSourceBruhatSummandLowerExpansionStatement`.

**Imaginary parameters.** For every real parameter \(\nu\) of \(P_I\), the parameter \(\mu(i\nu)\) is an imaginary parameter of the parabolic of index \(L\) in \(M_Q\): it lies in the range of `imaginaryParameter`.

**Continuation.** Let

- `term` be a function assigning to each complex parameter of \(P_I\) a function on the adelic points of \(G\), and \(D_t\) a set of complex parameters of \(P_I\);
- \(E_{L,a}\), for \(a\in\kappa\), be functions assigning to each complex parameter of the parabolic of index \(L\) a function on the adelic points of \(M_Q\), and \(D_L\) a set of such parameters;

and assume

- (a) for every adelic point \(g\) of \(G\), the function \(\lambda\mapsto\texttt{term}(\lambda)(g)\) is meromorphic in linear coordinates with domain of holomorphy \(D_t\);
- (b) there is a real number \(R_t\) such that \(\texttt{term}(\lambda)=\texttt{summand}(w,\varphi,\lambda)\), as functions on the adelic points of \(G\), for every \(\lambda\) that is \(R_t\)-regular for `r`;
- (c) for every \(a\) and every adelic point \(m\) of \(M_Q\), the function \(\mu\mapsto E_{L,a}(\mu)(m)\) is meromorphic in linear coordinates with domain of holomorphy \(D_L\);
- (d) for every \(a\) there is a real number \(R_a\) such that \(E_{L,a}(\mu)=E^{M_Q}(\,\cdot\,,v_a,\mu)\), as functions on the adelic points of \(M_Q\), for every \(R_a\)-regular \(\mu\).

Then for every \(\lambda\) in \(D_t\cap D\) with \(\mu(\lambda)\in D_L\), every relative split coordinate \(x\) of \(Q\), every \(k\in K\) and every adelic point \(m\) of \(M_Q\),

\[
  \bigl(\texttt{term}(\lambda)\bigr)_{x,k}(m)
  = \texttt{parameterPower}\bigl(s\lambda,\ a_x\bigr)\cdot
    \sum_{a\in\kappa}\mathrm{coeff}_a(\lambda)\,c_a(k)\,E_{L,a}\bigl(\mu(\lambda)\bigr)(m).
\]

The data \(\kappa\), \(v_a\), \(\mathrm{coeff}_a\), \(c_a\), \(D\), \(C\), \(R\), \(R_L\) are chosen before `term`, \(D_t\), \(E_{L,a}\), \(D_L\); they depend on \(\varphi\) and not on these families, on \(\lambda\), \(x\), \(k\) or \(m\).

The theorem `fullSourceBruhatSummandLowerContinuation` proves this statement under two further hypotheses of type `IsIwasawaCompact`: `hI`, that \(K\) is an Iwasawa compact for the source parabolic \(P_I\), and `hJ`, that \(K\) is an Iwasawa compact for the target parabolic \(P_J\).

## What is not asserted

The module does not prove `IntertwiningSquareIntegrableExpansionStatement`; it is the first premise of the implication.

The module does not assert that a family `term` with properties (a) and (b), or families \(E_{L,a}\) with properties (c) and (d), exist. It asserts no meromorphic continuation of the Bruhat summand or of the Eisenstein series of \(M_Q\); the continuation clause is an implication whose hypotheses are such continuations. In particular the imaginary parameters of \(P_I\) lie in \(D\), and their images under \(\mu\) are imaginary, but the identity is asserted at an imaginary \(\lambda\) only when \(\lambda\in D_t\) and \(\mu(\lambda)\in D_L\) for the given families.

The left side of the regular-region identity is the Lean definition of `summand`, whose intertwining integral and relative sum are totalized: the Bochner integral is zero where its integrand is not integrable, and the unconditional sum is zero where the family is not summable. Hypotheses (b) and (d) refer to these totalized definitions.

## Proof

**Fixed data and regular region.** `fullSourceBruhatSummandLowerExpansion`, applied with the six hypotheses and `hI`, `hJ`, gives \(\kappa\), \(v_a\), \(\mathrm{coeff}_a\), \(c_a\), \(D\), \(C\), \(R\), \(R_L\) with the properties listed under "Fixed data" and "Regular region".

**Imaginary parameters.** `fullSourceBruhatSummandEisenstein` gives a linear equivalence \(e\) from the parameters of \(P_I\) to those of \(P_J\) whose underlying linear map is `transportedParameter`, and which sends every imaginary parameter to an imaginary parameter. By `intrinsicNestedParameterEquiv_toLinearMap`, the equivalence `intrinsicNestedParameterEquiv` is, as a linear map, the restriction `parameterRestrict` of parameters along the morphism `intrinsicNestedParabolicHom` from the parabolic of index \(L\) to \(P_J\). By `imaginaryParameter_pullback`, the restriction of the imaginary parameter of a real parameter is the imaginary parameter of the pulled back real parameter. Hence \(\mu(i\nu)\) is imaginary. Write \(e_L\) for the composite linear equivalence \(\lambda\mapsto\mu(\lambda)\).

**Continuation.** Fix `term`, \(D_t\), \(E_{L,a}\), \(D_L\) with (a)–(d), and fix \(x\), \(k\), \(m\). Choose the thresholds \(R_a\) of (d), and a common upper bound \(R_{\max}\) of the finitely many \(R_a\); it exists because a finite set of real numbers is bounded above, also when \(\kappa\) is empty.

By definition of the slice, \(\bigl(\texttt{term}(\lambda)\bigr)_{x,k}(m)=\gamma\cdot\texttt{term}(\lambda)(g)\), where \(g=b_x\,m\,k\) is one adelic point of \(G\) and \(\gamma=\delta_Q^{-1/2}(b_x m)\) is one complex number, neither depending on \(\lambda\). By (a) and `isMeromorphicInCoordinatesOn_const`, the left side

\[
  \mathrm{lhs}(\lambda)=\gamma\cdot\texttt{term}(\lambda)(g)
\]

is meromorphic in linear coordinates with domain of holomorphy \(D_t\). Hypothesis (a) also contains the finite dimensionality of the space of parameters of \(P_I\).

For the right side

\[
  \mathrm{rhs}(\lambda)=\texttt{parameterPower}(s\lambda,a_x)\cdot\sum_{a}\mathrm{coeff}_a(\lambda)\,c_a(k)\,E_{L,a}(\mu(\lambda))(m),
\]

the factor \(\lambda\mapsto\texttt{parameterPower}(s\lambda,a_x)\) is meromorphic with domain of holomorphy the whole space, by `isMeromorphicInCoordinatesOn_parameterPower` and composition with \(e\) (`IsMeromorphicInCoordinatesOn.comp_linearEquiv`). Each summand is the product of \(\mathrm{coeff}_a\), the constant \(c_a(k)\) and the composition of \(\mu\mapsto E_{L,a}(\mu)(m)\) with \(e_L\); by (c) it is meromorphic with domain of holomorphy \(D\cap e_L^{-1}(D_L)\). If \(\kappa\) is nonempty, one summand shows that this set is open and dense in every chart (`IsMeromorphicInCoordinatesOn.isOpenDenseInCoordinates`), which is the hypothesis of `IsMeromorphicInCoordinatesOn.sum`; so the sum, and then \(\mathrm{rhs}\), is meromorphic with domain of holomorphy \(S=D\cap e_L^{-1}(D_L)\). If \(\kappa\) is empty, \(\mathrm{rhs}\) is the zero function, meromorphic with domain of holomorphy \(S\) the whole space. In both cases \(D\cap e_L^{-1}(D_L)\subseteq S\).

Let \(e_0\) be the linear chart of the space of parameters of \(P_I\) given by a basis. `relativeBruhatRegularPatch`, from the module `AdelicRelativeBruhatRegularPatch`, applied to this chart and the thresholds \(\max(R,R_t)\) and \(\max(R_L,R_{\max})\), gives a nonempty open set \(O\) of coordinates such that for every \(t\in O\) the parameter \(e_0(t)\) is \(\max(R,R_t)\)-regular for `r` and \(\mu(e_0(t))\) is \(\max(R_L,R_{\max})\)-regular. For such \(t\) and \(\lambda=e_0(t)\): \(\lambda\) is \(R_t\)-regular, so \(\texttt{term}(\lambda)=\texttt{summand}(w,\varphi,\lambda)\) by (b); \(\lambda\) is \(R\)-regular and \(\mu(\lambda)\) is \(R_L\)-regular, so the regular-region identity holds; and \(\mu(\lambda)\) is \(R_a\)-regular for every \(a\), so \(E_{L,a}(\mu(\lambda))=E^{M_Q}(\,\cdot\,,v_a,\mu(\lambda))\) by (d). Hence \(\mathrm{lhs}(e_0(t))=\mathrm{rhs}(e_0(t))\) for every \(t\in O\).

`IsMeromorphicInCoordinatesOn.eqOn_of_eqOn_open` states that two scalar functions meromorphic in linear coordinates that agree on a nonempty open set of one chart agree on the intersection of their domains of holomorphy. It gives \(\mathrm{lhs}=\mathrm{rhs}\) on \(D_t\cap S\). A parameter \(\lambda\in D_t\cap D\) with \(\mu(\lambda)\in D_L\) lies in \(D_t\cap S\), which is the statement.

## Sources

P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107. On p. 16, §4.1, the operators \(M(w,\lambda) : A^2_P(G)\to A^2_Q(G)\) are recalled, the relative Eisenstein series \(E^Q_P\) is characterized by (4.1) through its slices on \(M_Q\) and is said to be analytic on the imaginary axis, the summands of the constant term formula (4.2), for generic \(\lambda\), are \(E^Q_{Q_s}(\cdot, M(s,\lambda)\varphi_{P_s}, s\lambda)\), where \(\varphi_{P_s}\) is the constant term of the inducing form along \(P_s\), and the summands of the weak constant term formula (4.3), for imaginary \(\lambda\), are \(E^Q_{Q_s}(\cdot, M(s,\lambda)\varphi, s\lambda)\) with \(s\) in \(W(P,Q)\); the weak constant term is said to be holomorphic in a neighborhood of the imaginary axis at the top of p. 17. For a full-source index, the only indices this module treats, \(P_s=P_I\) and \(\varphi_{P_s}=\varphi\). The slice normalization is (3.5), p. 14. On pp. 20–21, in the sentence after (5.2), the source uses (4.3) and (4.1) together with the analyticity of \(M(w,\lambda)\) in \(\lambda\) to reduce an estimate of the weak constant term for imaginary parameters to the induction hypothesis. The statement here is the corresponding passage from the region of convergence to other parameters for one full-source summand: the slice identity (4.1), with \(M(s,\lambda)\varphi\) expanded in fixed elements of \(A^2\), extends by the identity theorem to any meromorphic continuations of its two sides. The source takes the continuations of Eisenstein series from the literature it cites; here they are hypotheses. [Delorme 2023](https://doi.org/10.1016/j.aim.2023.109107)

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in *On Certain L-Functions*, Clay Mathematics Proceedings 13, American Mathematical Society (2011), pp. 309–331; §2, p. 312, "Working hypothesis": for \(\varphi\in A^2_P\) the operator \(M(w,\lambda)\varphi\) is meromorphic with values in a finite-dimensional subspace of \(A^2_Q\), and is holomorphic on the imaginary axis. The premise `IntertwiningSquareIntegrableExpansionStatement` is the Library's formulation of it; the page of the module `AdelicIntertwiningSquareIntegrableExpansionStatement` describes how that formulation extends the hypothesis of the source to all presented parabolics and all maximal compact subgroups with the Iwasawa decompositions.
