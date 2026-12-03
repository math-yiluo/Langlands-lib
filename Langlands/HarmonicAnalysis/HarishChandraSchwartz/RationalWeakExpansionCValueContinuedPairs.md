# The c-value through two regular continued pairs

This module computes the value of a regular extension `CExtensionAt` at a unitary character
\(z\) from two continued pairs (`ContinuedPair`) of the signed auxiliary factors. The positive
pair is assumed regular at the auxiliary parameter of the transported parameter \(x_z\) and the
negative pair at that of \(x_z^{-1}\). The value is then the tensor of the two continued compact
factors `cFactorContinuedOnCompact` between the inverse source chart and the target map. The
module also gives the lower coefficient of this value in the integral form of the module
`RationalWeakExpansionCValueCoefficient`.

The starting region of a continued pair need not meet the transported interior \(\Omega\) of
the joint convergence domain, and its denominator may vanish at points of \(\Omega\). So the
pair does not by itself give a whole-operator continuation of the actual compact factor on
\(\Omega\) that is regular at \(x_z\). The proof therefore only uses clearing identities
\(N=d\cdot F\) on \(\Omega\), with a global polynomial numerator \(N\) and a regular denominator
\(d\) that does not vanish at \(x_z\). Two such identities build a second `CExtensionAt` at
\(z\), and `CExtensionAt.value_eq` identifies the values.

## Generic lemmas

The first sections are in namespace `Langlands.Plancherel.UnramifiedOperatorFamily`.

- `RationalOperatorContinuationData.clears_of_isOpen` concerns a connected reductive group
  \(G\) over a nonarchimedean local field whose valuation-image projection is continuous, a
  region \(D\) of unramified characters of \(G\), and a whole-operator continuation \(p\)
  (`RationalOperatorContinuationData D A`) of a family \(A\) on \(D\). Let \(d\) be a regular
  function and \(N\) a family that is polynomial on all characters. If \(N(\chi)=d(\chi)A(\chi)\)
  on a nonempty open subset \(U\subseteq D\), then \(N(\chi)=d(\chi)A(\chi)\) for every
  \(\chi\in D\). For a vector \(v\), the function
  \(\chi\mapsto d_p(\chi)N(\chi)v-d(\chi)N_p(\chi)v\), with \(d_p\), \(N_p\) the denominator and
  numerator of \(p\), is polynomial on all characters. It vanishes on \(U\) by the clearing
  identity of \(p\), hence everywhere by `rationalUnramifiedPolynomial_eq_zero_of_isOpen`. On
  \(D\) the clearing identity of \(p\) turns this into
  \(d_p(\chi)N(\chi)v=d_p(\chi)d(\chi)A(\chi)v\), and \(d_p\) does not vanish on \(D\).
- `IsPolynomialOperatorOn.transport_comp`: for an isomorphism \(e:H\cong J\) of affine group
  schemes, a polynomial family \(N\) on the unramified characters of \(J\), a polynomial family
  \(L\) on those of \(H\) and a fixed linear map \(R\), the family
  \(z\mapsto R\circ N(e_*z)\circ L(z)\) is polynomial on all characters of \(H\). Here \(e_*\) is
  `rationalUnramifiedCharacterTransport e`. The proof combines `parameterPullback`, `comp` and
  `postcomp`.
- `IsPolynomialOperatorOn.inv_univ`: \(y\mapsto A(y^{-1})\) is polynomial on all parameters when
  \(A\) is.
- `IsPolynomialOperatorOn.transport_univ`: for an isomorphism \(e\) of topological groups,
  \(w\mapsto A(\Phi_e^{-1}w)\) is polynomial on all parameters when \(A\) is, where \(\Phi_e\) is
  `unramifiedCharactersHomeomorph e ν`. The regular coefficients are transported by
  `unramifiedRegularFunctionsEquiv`.

## One continued factor

The section `Factor`, in namespace `Langlands.HarishChandraSchwartz.WeakExpansion`, has the
data of `cFactorContinuedOnCompact` (module `RationalWeakContinuedFactorCompact`). These are a
connected reductive group with a maximal split torus, a generic cocharacter, the root subsets
`I`, `I'`, a standard cocharacter \(\zeta\), a normalizer lift `n` with `hn`, a cocharacter
\(\alpha\) whose centralizer is the standard Levi of `I'`, a compact open subgroup \(K\) with an
Iwasawa decomposition, `hCST`, a smooth representation \(B\) of the standard Levi \(M_1\), and a
compact open subgroup \(K'\) of the lower ambient group with an Iwasawa decomposition. Let \(p\)
be a continued pair for the auxiliary pair of parabolic subgroups with the conjugated
representation. Write \(\mathrm{par}\) for the auxiliary parameter map
`rationalUnramifiedParameterHomeomorph` of the inverse of `factorParameterIso`, \(D_\alpha\) for
`cFactorConvergenceRegion`, \(L_c\) and \(R_c\) for `cFactorCompactTranslation` and
`cFactorCompactRestriction`, and \(F\) for the actual compact factor `cFactorOnCompact`. The
premise `hKL` says that \(K'\) maps into \(K\).

- `continuedPairRegion_subset`: \(\mathrm{par}^{-1}(p.\mathrm{region})\subseteq D_\alpha\), from
  `p.converges` and `cFactorConvergenceRegion_eq`.
- `continuedPairNumerator p y` is \(R_c(1)\circ N_p(\mathrm{par}\,y)\circ L_c(y)\), with \(N_p\)
  the numerator of `p.presentation`. `continuedPairDenominator p` is the denominator of
  `p.presentation` pulled back along `rationalUnramifiedRegularFunctionsEquiv`, and
  `continuedPairDenominator_val` states that its value at \(y\) is \(d_p(\mathrm{par}\,y)\).
- `continuedPairNumerator_polynomial`: the pulled-back numerator is polynomial on all
  parameters, by `transport_comp` and `cFactorCompactTranslation_polynomial`.
- `continuedPairCompact_eq`: on \(\mathrm{par}^{-1}(p.\mathrm{region})\),
  \(F(y)=R_c(y)\circ J_p(\mathrm{par}\,y)\circ L_c(y)\), with \(J_p\) the restricted compact
  family of the pair. This is `cFactorOnCompact_eq`.
- `continuedPairDenominator_ne_zero`: the pulled-back denominator does not vanish at \(x\) when
  \(\mathrm{par}\,x\in p.\mathrm{regularRegion}\).
- `continuedPairNumerator_eq` (with `hKL`): on \(\mathrm{par}^{-1}(p.\mathrm{region})\) the
  pulled-back numerator equals the pulled-back denominator times \(F(y)\). It combines the
  clearing identity of `p.presentation`, `cFactorCompactRestriction_eq` (with `hKL` the
  restriction does not depend on the parameter) and `continuedPairCompact_eq`.
- `continuedPairNumerator_continued` (with `hKL`): at \(x\) with
  \(\mathrm{par}\,x\in p.\mathrm{regularRegion}\), the pulled-back numerator divided by the
  pulled-back denominator is `cFactorContinuedOnCompact … p x hx …`.
- `exists_continuedPair_clearing` concerns a split component `sc` of the Levi scheme, an
  irreducible admissible \(B\), `hKL`, an open subset \(U\subseteq D_\alpha\), a continued pair
  \(p\) and \(x\) with \(\mathrm{par}\,x\in p.\mathrm{regularRegion}\). It gives a regular
  function \(d\) and a family \(N\), polynomial on all parameters, with \(N(y)=d(y)F(y)\) for
  \(y\in U\), \(d(x)\neq0\), and \(d(x)^{-1}N(x)\) equal to the continued compact factor of \(p\)
  at \(x\). The sets \(U\) and \(\mathrm{par}^{-1}(p.\mathrm{region})\) may be disjoint. The
  proof takes the pulled-back numerator and denominator of \(p\). The set
  \(U\cup\mathrm{par}^{-1}(p.\mathrm{region})\) is open, nonempty and contained in \(D_\alpha\),
  so `exists_cFactorOnCompactContinuationWithPoles` gives a whole-operator continuation of \(F\)
  on it. The pulled-back denominator and numerator are shared by the polynomial, clearing
  and regular-value witnesses. The clearing identity on \(\mathrm{par}^{-1}(p.\mathrm{region})\)
  is `continuedPairNumerator_eq`. `clears_of_isOpen` for the Levi scheme of `I`, which is
  connected reductive by `lowerAmbient_isConnectedReductive`, extends the identity to the
  union. Evaluating it at the inclusion of \(U\) gives the required identity on \(U\).

## The signed c-value

The section `Signed` has the data of `CExtensionAt` (module
`RationalWeakExpansionRegularPointInputs`): the data above without \(\alpha\), \(B\) and
\(K'\), a second standard cocharacter \(\zeta'\) for `I'`, `hRefl`, an irreducible admissible
representation \(\pi\) of \(M_1\), and a lower density package `PM`, whose compact subgroup
`lowerK PM` plays the role of \(K'\). Let \(D\) be `cDomain`, \(\Phi\) the character
homeomorphism `unramifiedCharactersHomeomorph`, \(\Omega=\Phi^{-1}(\operatorname{int}D)\) and
\(\Omega^\vee=\Omega^{-1}\). Let \(F_+\) be `cFactorOnCompact` for \(\zeta'\),
`outerCentralizer_pos` and \(\pi\), and \(F_-\) the same for \(-\zeta'\), `outerCentralizer_neg`
and the contragredient of \(\pi\). As in `RationalWeakExpansionCValueCoefficient`,
\(\operatorname{source}\) is the inverse of `cCompactSourceChart`, \(\operatorname{target}\) is
`cCompactTargetMap`, and \(x_z\) is the transported parameter of a unitary character \(z\).

- `lowerK_mem_ambient`: if the compact subgroup of `PM` is `leviSchemeCompact` of \(K\) for
  `I'`, then the image of every \(k\in K'\) under the point equivalence of the centralizer of
  \(\alpha\) lies in \(K\). This is the premise `hKL` of the factor section.
- `clearingDenominator dpos dneg` is the regular function
  \(w\mapsto d_+(\Phi^{-1}w)\,d_-((\Phi^{-1}w)^{-1})\) on the unramified characters of
  \(M_I(F)\) (`clearingDenominator_val`). `clearingNumerator Npos Nneg w` is
  \(\operatorname{target}\circ(N_+(\Phi^{-1}w)\otimes N_-((\Phi^{-1}w)^{-1}))\circ\operatorname{source}\)
  (`clearingNumerator_apply`). It is polynomial when \(N_+\) and \(N_-\) are
  (`clearingNumerator_polynomial`, from `tensor`, `inv_univ`, `precomp`, `postcomp` and
  `transport_univ`).
- `inv_mem_jointInterior_inv`: \(y\in\Omega\) implies \(y^{-1}\in\Omega^\vee\).
- `clearing_tensor_eq`, `signed_tensor_eq_family` and `clearingNumerator_clears`: assume
  \(N_+=d_+F_+\) on \(\Omega\) and \(N_-=d_-F_-\) on \(\Omega^\vee\). Then on the interior of
  \(D\) the clearing numerator is the clearing denominator times the compact c-family
  `lowerCompactCFamily`. The tensor of the two signed factors is that family on \(\Omega\) by
  `cCompactFamily_eq_tensor`.
- `clearingDenominator_regular`: the clearing denominator does not vanish at \(z\) when
  \(d_+(x_z)\neq0\) and \(d_-(x_z^{-1})\neq0\).
- `clearingExtension C …` is the `CExtensionAt` at \(z\) with this denominator and numerator.
  The nonemptiness of the interior of \(D\) is taken from a given extension \(C\).
- `cExtensionAt_value_eq_of_clearing`: under these clearing identities and nonvanishing
  conditions, every `CExtensionAt` \(C\) at \(z\) satisfies
  \[
  C.\mathrm{value}=\operatorname{target}\circ\bigl(d_+(x_z)^{-1}N_+(x_z)\otimes
    d_-(x_z^{-1})^{-1}N_-(x_z^{-1})\bigr)\circ\operatorname{source}.
  \]
  It is `CExtensionAt.value_eq` for \(C\) and `clearingExtension C …`, followed by distributing
  the scalar over the tensor product. The denominators may vanish elsewhere on \(\Omega\).
- `exists_clearing_pos` and `exists_clearing_neg` are `exists_continuedPair_clearing` with
  \(U=\Omega\) and \(U=\Omega^\vee\), using the inclusions `cValueCoefficient_subset_pos` and
  `cValueCoefficient_subset_neg` and `lowerK_mem_ambient`. For the negative factor, the
  contragredient of \(\pi\) is irreducible and admissible by
  `SmoothRep.isIrreducible_contragredient_iff` and `SmoothRep.isAdmissible_contragredient_iff`.

`cExtensionAt_value_eq_continuedPairs` concerns a split component `sc` of the Levi scheme of
`I`, the premise that the compact subgroup of `PM` is `leviSchemeCompact` of \(K\) for `I'`, a
unitary character \(z\), a `CExtensionAt` \(C\) at \(z\), a continued pair \(p_+\) of the
positive factor with \(\mathrm{par}_+(x_z)\in p_+.\mathrm{regularRegion}\) and a continued pair
\(p_-\) of the negative factor with \(\mathrm{par}_-(x_z^{-1})\in p_-.\mathrm{regularRegion}\).
It states
\[
C.\mathrm{value}=\operatorname{target}\circ\bigl(F^{c}_{+}(p_+,x_z)\otimes
  F^{c}_{-}(p_-,x_z^{-1})\bigr)\circ\operatorname{source},
\]
where \(F^c_\pm\) is `cFactorContinuedOnCompact` of the positive, resp. negative, factor. The
proof applies `exists_clearing_pos` and `exists_clearing_neg`, then
`cExtensionAt_value_eq_of_clearing`. The normalized numerators at \(x_z\) and \(x_z^{-1}\) are
the two continued factors.

`CExtensionAtContinuedPairsStatement` states this for every split component, every unitary
character, every extension and all such pairs. `cExtensionAtContinuedPairs` proves it.

`cValueTensorCoefficient_of_continuedPairs` has the same hypotheses together with linear maps
\(P\), \(Q\) and equations `hP : F^c_+(p_+, x_z) = P`, `hQ : F^c_-(p_-, x_z⁻¹) = Q`, a vector
\(v\) of the induced representation of the twist representative, a vector \(\ell\) of its smooth
dual and a lower rational point \(m\). It states the formula of
`CValueTensorCoefficientStatement` for these \(P\) and \(Q\):
\[
\operatorname{lowerCoeff}_z\bigl(C.\mathrm{value}((\texttt{compactTensor}\ z)^{-1}(v\otimes\ell))\bigr)(m)
 =\lambda_\gamma\int_{K'}\Bigl\langle
   (\kappa^\vee_{T,\sigma z_1})^{-1}\bigl(\delta(Q\,\kappa^\vee_S(E(\ell)))\bigr)(k),\
   \kappa_{T,\sigma z_1}^{-1}\bigl(P\,\kappa_S(v)\bigr)(km)\Bigr\rangle\,d\kappa'(k),
\]
with the notation of `RationalWeakExpansionCValueCoefficient`. The proof obtains the
continued-pair tensor from `cExtensionAt_value_eq_continuedPairs`. Congruence of the tensor
and its two fixed chart maps transports that equality along `hP` and `hQ`. The resulting
factorization gives the hypothesis of `cValueTensorCoefficient` for \(P\) and \(Q\).

## Source

Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d’après Harish-Chandra*,
J. Inst. Math. Jussieu 2 (2003), registered as `waldspurger-2003-plancherel`. On printed p. 289
the operator \(c_{P'|P}(s,\omega)\) is defined on \(v\otimes\check v\) as \(\gamma(G|M')^{-1}\)
times the tensor product of \(J_{P_s|s\cdot P}(s\omega)\lambda(s)v\) and
\(\tilde J_{P_s|s\cdot P}(s\check\omega)\lambda(s)\check v\). The same page states that this
operator is rational in \(\omega\) and regular at the \(G\)-regular points of the orbit, by
Proposition IV.2.2. The intertwining operators away from their domain of convergence are the
rational continuations of IV.1 (printed pp. 276–277). Their values at \(\omega\) enter the
vectors \(v_s\), \(\check v_s\) in the proof of Proposition V.1.1 (printed p. 289) and the
per-index evaluation on printed p. 290.

The Library realizes the c-operator in fixed compact pictures. Its value at a unitary
character is the value of any regular extension `CExtensionAt`. This module proves that this
value is the tensor of the continuations of the two signed factors wherever continued pairs of
the factors are regular, which is the compatibility used implicitly in the definition on
printed p. 289. The clearing argument through the identity theorem for polynomial families is
the Library's own route.
