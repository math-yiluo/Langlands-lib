# A full-source Bruhat summand as a finite combination of lower Eisenstein series

Let \(F\) be a number field and \(G\) a group scheme over \(F\) whose structure morphism is affine and locally of finite type and whose total space is affine. Let `fam` be a standard parabolic family of \(G\); it carries the connected reductivity of \(G\). Let \(K\) be a subgroup of the adelic points of \(G\). Let `b` be standard Bruhat constant term data for standard indices \(I\) and \(Q\), and let `w` be a full-source index of `b`: the source intersection of that Bruhat piece is the inducing parabolic \(P_I\) itself. Write \(J\) for the target index of `w`, a standard index below \(Q\), \(M_Q\) for the standard Levi of \(Q\), \(K_M\) for the inverse image of \(K\) in the adelic points of \(M_Q\), and \(L\) for the index `intrinsicStandardIndex Q J` of the intrinsic standard family of \(M_Q\); its parabolic is \(P_J\cap M_Q\).

The module has two results. The first is a linearity property of the defining sum of an Eisenstein series. The second, `fullSourceBruhatSummandLowerExpansion`, takes the finite expansion of intertwining operators on square-integrable inducing forms as a premise and concludes, on a region of regular parameters, that every normalized slice on \(M_Q\) of a full-source Bruhat summand is a finite combination of Eisenstein series of \(M_Q\) of fixed square-integrable inducing forms.

## Linearity over a finite index type

`IsIwasawaCompact.eisensteinSeries_fintype_sum_mul` concerns a group scheme \(G\) over \(F\), a morphism \(p : P \to G\) of group schemes, and a subgroup \(K\) of the adelic points of \(G\) that is an Iwasawa compact for \(p\) (`IsIwasawaCompact p K`). Let \(\kappa\) be a finite type, \(w_i\) functions on the adelic points and \(\beta_i\) complex numbers, for \(i\in\kappa\), \(\lambda\) a complex parameter of \(P\) and \(x\) an adelic point. If for every \(i\) the family of terms `eisensteinTerm` of \(w_i\) at \(\lambda\) and \(x\) is summable, then

\[
  E\Bigl(x,\ \sum_i \beta_i w_i,\ \lambda\Bigr)=\sum_i \beta_i\,E(x, w_i,\lambda),
\]

where \(E\) is `IsIwasawaCompact.eisensteinSeries`, the unconditional sum of the terms. The proof writes each term of the left side as the finite sum of the scaled terms and exchanges the finite sum with the unconditional sum, which the summability hypothesis permits. Without that hypothesis the identity can fail, because an unconditional sum of a non-summable family is zero by convention.

## The expansion statement

`FullSourceBruhatSummandLowerExpansionStatement` has the following parameters.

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

Then there are a finite type \(\kappa\), functions \(v_a\) on the adelic points of \(M_Q\), functions \(\mathrm{coeff}_a\) on the complex parameters of \(P_I\) and functions \(c_a\) on \(K\), for \(a\in\kappa\), a set \(D\) of complex parameters of \(P_I\), and real numbers \(C\), \(R\), \(R_L\), such that:

- every \(v_a\) is a square-integrable inducing form of the parabolic of index \(L\) in \(M_Q\), for \(K_M\) and the restricted data;
- \(D\) contains every imaginary parameter of \(P_I\);
- every \(\mathrm{coeff}_a\) is meromorphic in linear coordinates with domain of holomorphy \(D\) (`IsMeromorphicInCoordinatesOn`);
- every \(c_a\) is continuous on \(K\), and \(|c_a(k)|\le C\) for all \(a\) and \(k\);
- for every complex parameter \(\mu\) of the parabolic of index \(L\) that is \(R_L\)-regular, every \(a\) and every adelic point \(m\) of \(M_Q\), the family of terms of the Eisenstein series of \(v_a\) at \(\mu\) and \(m\) is summable;
- for every complex parameter \(\lambda\) of \(P_I\) that is \(R\)-regular for `r` and whose transported restricted parameter \(\mu(\lambda)\) is \(R_L\)-regular, every relative split coordinate \(x\) of \(Q\), every \(k\in K\) and every adelic point \(m\) of \(M_Q\),
  \[
    \bigl(\texttt{summand}(w,\varphi,\lambda)\bigr)_{x,k}(m)
    = \texttt{parameterPower}\bigl(s\lambda,\ a_x\bigr)\cdot
      \sum_{a\in\kappa}\mathrm{coeff}_a(\lambda)\,c_a(k)\,E^{M_Q}\bigl(m,\ v_a,\ \mu(\lambda)\bigr).
  \]

Here \(s\lambda\) is the transported parameter `transportedParameter` of `w`, a parameter of \(P_J\); \(\mu(\lambda)\) is its image under `intrinsicNestedParameterEquiv`, the restriction of parameters of \(P_J\) to the parabolic of index \(L\) in \(M_Q\); \(a_x\) is `liftedRelativeSplitPoint`, the lift to \(P_J\) of the relative split point of \(Q\) with coordinate \(x\); the left side is the normalized slice `normalizedRelativeLeviSlice x k`, which sends a function \(f\) to \(m\mapsto\delta_Q^{-1/2}(b_x m)\,f(b_x\,m\,k)\) with \(b_x\) the relative split point; and \(E^{M_Q}\) is `IsIwasawaCompact.eisensteinSeries` for `hL`.

Regularity is `ParabolicRootPresentation.IsRegularParameter`: a parameter is \(R\)-regular when the positive definite form of the presentation, evaluated on the restriction of its real part to the split component and on a root of the split component in the unipotent radical, exceeds \(R\) for every such root. For \(\lambda\) the presentation is `r`. For \(\mu\) it is the presentation that the intrinsic standard family of \(M_Q\) gives for the index \(L\), with the split component of that index and the maximal split torus of the family.

The forms \(v_a\), the coefficients, the set \(D\) and the three constants do not depend on \(\lambda\), \(x\), \(k\) or \(m\).

The theorem `fullSourceBruhatSummandLowerExpansion` proves this statement under two further hypotheses of type `IsIwasawaCompact`: `hI`, that \(K\) is an Iwasawa compact for the source parabolic \(P_I\), and `hJ`, that \(K\) is an Iwasawa compact for the target parabolic \(P_J\).

## What is not asserted

The module does not prove `IntertwiningSquareIntegrableExpansionStatement`; it is the first premise of the implication.

The displayed identity is asserted only for parameters in the regular region described, where each lower Eisenstein series is the sum of a summable family. Nothing is asserted about \(\lambda\) outside that region. In particular the module asserts no meromorphic continuation of the summand or of the lower Eisenstein series, and no identity on the imaginary axis. The inclusion of the imaginary parameters in \(D\) is a property of the coefficients alone; it is inherited from the premise.

The left side is the Lean definition of `summand`, whose intertwining integral and relative sum are totalized: the Bochner integral is zero where its integrand is not integrable, and the unconditional sum is zero where the family is not summable. The module does not assert that the region where \(\lambda\) is \(R\)-regular and \(\mu(\lambda)\) is \(R_L\)-regular is nonempty.

## Proof

`fullSourceBruhatSummandEisenstein` gives a Weyl conjugation \(c : M_J\to M_I\) by the chosen lift of `w`, a parameter equivalence equal to `transportedParameter`, and, for every function \(\varphi\) left invariant under the adelic radical and rational Levi of \(P_I\) and every \(\lambda\), the identity

\[
  \bigl(\texttt{summand}(w,\varphi,\lambda)\bigr)_{x,k}
  =\texttt{parameterPower}(s\lambda, a_x)\cdot E^{M_Q}\bigl(\,\cdot\,,\ T(\lambda)_{x,k},\ \mu(\lambda)\bigr),
\]

where \(T(\lambda)\) is `IsIwasawaCompact.intertwiningOperator` of \(\varphi\) at \(\lambda\) for the pair \(P_I\), \(P_J\). A square-integrable inducing form has this left invariance, so the identity applies to \(\varphi\).

The premise `IntertwiningSquareIntegrableExpansionStatement` is applied to the parabolics \(P_I\) with the presentation `r` and \(P_J\) with the presentation of the family, the Weyl conjugation \(c\), the Levi retraction of \(P_J\) and the compact \(K\). It gives finitely many square-integrable inducing forms \(\psi_i\) of \(P_J\), coefficients \(\mathrm{co}_i\) meromorphic with a common domain \(D\) containing the imaginary parameters, and a threshold \(R\) such that \(T(\lambda)=\sum_i \mathrm{co}_i(\lambda)\psi_i\) pointwise for every \(R\)-regular \(\lambda\).

For each \(i\), `nestedLeviInducingProfiles`, applied to the nested pair \(J\le Q\), gives finitely many square-integrable inducing forms \(v_{i,1},\dots,v_{i,n_i}\) of the parabolic of index \(L\) in \(M_Q\) and continuous functions \(c_{i,t}\) on \(K\) with a common bound, such that \((\psi_i)_{x,k}=\sum_t c_{i,t}(k)\,v_{i,t}\) for every \(x\) and \(k\). This uses hypotheses 2–5. The index type \(\kappa\) is the set of pairs \((i,t)\); the form of the pair is \(v_{i,t}\), its coefficient in \(\lambda\) is \(\mathrm{co}_i\), and its coefficient on \(K\) is \(c_{i,t}\). The constant \(C\) is a common upper bound of the finitely many bounds; such a bound exists because a finite set of real numbers is bounded above, also when the family is empty.

The restriction of `rho` to \(M_Q\) is a closed embedding, as a composite of the closed embeddings of the Levi in the parabolic, of the parabolic in \(G\), and `rho`. For each pair \(a\), `eisensteinAbsoluteConvergence`, in the form `EisensteinAbsoluteConvergenceStatement.exists_summable_eisensteinTerm`, applied to \(M_Q\), the parabolic of index \(L\), the compact \(K_M\) and the automorphic form underlying \(v_a\), gives a threshold above which the terms of the Eisenstein series of \(v_a\) are summable at every point. \(R_L\) is a common upper bound of these finitely many thresholds, which again exists also when there is no pair.

Let \(\lambda\) be \(R\)-regular with \(\mu(\lambda)\) \(R_L\)-regular. The slice is linear and the normalizing factor is common to all terms, so the two expansions give, for every point \(y\) of \(M_Q\),

\[
  T(\lambda)_{x,k}(y)=\sum_{(i,t)}\mathrm{co}_i(\lambda)\,c_{i,t}(k)\,v_{i,t}(y).
\]

`IsIwasawaCompact.eisensteinSeries_fintype_sum_mul`, with the summability at \(\mu(\lambda)\), turns the Eisenstein series of this finite combination into the finite combination of the Eisenstein series. Substituting in the identity of the first step gives the statement.

## Sources

P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107. On p. 16, §4.1, the operators \(M(w,\lambda) : A^2_P(G)\to A^2_Q(G)\) are recalled, the relative Eisenstein series \(E^Q_P\) is characterized by (4.1) through its slices on \(M_Q\), the summands of the constant term formula (4.2), for generic \(\lambda\), are \(E^Q_{Q_s}(\cdot, M(s,\lambda)\varphi_{P_s}, s\lambda)\), where \(\varphi_{P_s}\) is the constant term of the inducing form along \(P_s\), and the summands of the weak constant term formula (4.3), for imaginary \(\lambda\), are \(E^Q_{Q_s}(\cdot, M(s,\lambda)\varphi, s\lambda)\) with \(s\) in \(W(P,Q)\). For an index \(w\) of `b.FullSourceIndex`, the only indices this module treats, \(P_s=P_I\) and \(\varphi_{P_s}=\varphi\), so the summand of (4.2) is \(E^Q_{Q_s}(\cdot, M(s,\lambda)\varphi, s\lambda)\); these are the terms that appear in (4.3). The slice normalization is (3.5), p. 14. The statement here is the slice identity (4.1) for such a full-source summand with \(M(s,\lambda)\varphi\) expanded in fixed elements of \(A^2\), on the region where the two regularity hypotheses hold. [Delorme 2023](https://doi.org/10.1016/j.aim.2023.109107)

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in *On Certain L-Functions*, Clay Mathematics Proceedings 13, American Mathematical Society (2011), pp. 309–331; §2, p. 312, "Working hypothesis": for \(\varphi\in A^2_P\) the operator \(M(w,\lambda)\varphi\) is meromorphic with values in a finite-dimensional subspace of \(A^2_Q\), and is holomorphic on the imaginary axis. The premise `IntertwiningSquareIntegrableExpansionStatement` is the Library's formulation of it; the page of the module `AdelicIntertwiningSquareIntegrableExpansionStatement` describes how that formulation extends the hypothesis of the source to all presented parabolics and all maximal compact subgroups with the Iwasawa decompositions.
