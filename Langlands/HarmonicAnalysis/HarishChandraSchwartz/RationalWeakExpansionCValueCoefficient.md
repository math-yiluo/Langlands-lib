# Lower coefficients of a continued compact c-value

This module computes the lower compact coefficient `lowerCompactCoefficient` of the value of a
regular extension `CExtensionAt` at a unitary character. The value is evaluated on a pure
tensor, either a pure tensor of the source compact chart or the compact picture of a
coefficient tensor \(v\otimes\ell\). The answer is an explicit integral over the compact open
subgroup \(K'\) of the lower group. The value is assumed to factor as the target map after the
tensor product of two operators \(P\), \(Q\) between compact pictures after the inverse source
chart, and the integrand pairs the images under \(Q\) and \(P\). For the two continued signed
compact factors this is the per-index coefficient identity in the weak constant-term expansion
of Waldspurger's Proposition V.1.1.

## Two generic lemmas

The first section, in namespace `Langlands.Plancherel`, has the data of
`CompactProductChartCoefficient`. These are a locally compact, second countable, Hausdorff
nonarchimedean group \(G\) with Borel structure, a semidirect decomposition
`h : IsSemidirectDecomposition P M U` with closed \(P\), \(U\) and continuous Levi projection,
`K : OpenSubgroup G` with compact underlying set and \(G=PK\) (`hPK`), continuous positive
characters `ν i` of \(M\), unimodularity `hG` and the modulus comparison `hδ` on \(P\). They
also include a smooth complex representation `A` of \(M\), whose twist by an unramified
parameter \(z\) is written \(B(z)\). As there, \(\kappa_z\), \(\kappa^\vee_z\) and
\(\kappa_{2,z}\) are `unramifiedNormalizedInductionCompactEquiv`, `normalizedDualCompactEquiv`
and `productInducedCompactEquiv` at \(z\), and \(\operatorname{chart}_w\) is
`normalizedCompactProductChart` at \(w\).

- `coefficientMap_comp_compactProductChart` is `coefficientMap_compactProductChart` with
  `CompactInduction.coefficientMap` of \(B(z)\) and \(\kappa_{2,z}^{-1}\) composed into one
  linear map. That map is applied to \(\operatorname{chart}_w(a\otimes b)\) and evaluated at
  \(x\in G\). The result is
  \(\int_K\langle(\kappa^\vee_z)^{-1}(b)(k),\ \kappa_z^{-1}(a)(kx)\rangle\,d\kappa(k)\), with
  \(\kappa\) the Haar probability `CompactInduction.measure K hK`.
- `productInducedCompactEquiv_coefficientTensorEquiv_symm_tmul` concerns any two parameters
  \(z,w\), an admissibility witness `hA` of \(B(z)\), a vector \(v\) of the normalized induction
  of \(B(z)\) and a vector \(\ell\) of its smooth dual. It states
  \[
  \kappa_{2,z}\bigl(\Theta^{-1}(v\otimes\ell)\bigr)
    =\operatorname{chart}_w\bigl(\kappa_z(v)\otimes\kappa^\vee_z(E(\ell))\bigr),
  \]
  where \(\Theta\) is `CompactInduction.coefficientTensorEquiv` and \(E\) is
  `CompactInduction.integralDualEquiv`. \(E\) identifies the smooth dual of the induced
  representation with the induction of the smooth dual by the probability-normalized pairing
  over \(K\) (`integralDualEquiv_pairing`).
  The proof uses the definition of \(\Theta^{-1}\) on a pure tensor, which is
  `normalizedProductInductionTensorEquiv` of \(v\otimes E(\ell)\), and the definition of the
  chart at \(z\). It cancels \(\kappa_z^{-1}\kappa_z\) and \((\kappa^\vee_z)^{-1}\kappa^\vee_z\)
  and finishes with `normalizedCompactProductChart_eq`, which replaces the chart at \(z\) by the
  chart at \(w\).

## Data of the c-value formulas

The second section, in namespace `Langlands.HarishChandraSchwartz.WeakExpansion`, has the data
of `CExtensionAtSignedTensorStatement` (module `RationalWeakExpansionCValueTensor`). These are
a connected reductive group with a maximal split torus, a generic cocharacter, standard
cocharacters \(\zeta\), \(\zeta'\) for the root subsets of `I` and `I'`, a normalizer lift
`n` with `hn`, the compact open `K` with `hK` and `hPK`, `hRefl`, `hCST`, an irreducible
admissible representation \(\pi\) of the standard Levi, and a lower density package `PM`.

Write \(C_S\) and \(C_S^\vee\) for the compact pictures (`CompactInductionPicture`) of the
source induction of \(\pi\) and of its contragredient, and \(C_T\), \(C_T^\vee\) for those of
the lower induction of the pulled-back representation \(A_s=\pi\circ e_s^{-1}\) and of the
pullback of the contragredient. Write \(\operatorname{source}\) for the inverse of the source
compact chart `cCompactSourceChart`, written \(\operatorname{chart}_S\), and
\(\operatorname{target}\) for `cCompactTargetMap`.

For a unitary character \(z\), \(z_1\) is \(z\) seen as an unramified character, and \(x_z\)
is its transported parameter, the inverse of `unramifiedCharactersHomeomorph` applied to
\(z_1\). Let \(\sigma\) be `lowerUnramifiedCharacterConjugation`, \(\kappa_T\) and
\(\kappa_T^\vee\) the compact pictures of the lower induction of \(A_s\) and of its dual at
\(\sigma(z_1)\), and \(\delta\) the compact-picture transport of the inverse of the comparison
`contragredientPullbackIso`. Let \(\lambda_\gamma\) be the inverse of
`RationalDynamicSource.gammaReal` for \(\zeta'\). The lower coefficient of \(X\) at \(m\) is
`lowerCompactCoefficient z X m`, written \(\operatorname{lowerCoeff}_z(X)(m)\). It is the
probability-normalized coefficient map of \(A_s\) twisted by \(\sigma(z_1)\) composed with the
inverse compact product picture. Here \(m\) is a rational point of the lower ambient group.

## The chart form

`cValue_chartS_tmul` concerns a unitary character \(z\), a `CExtensionAt` \(C\) at \(z\), and
linear maps \(P:C_S\to C_T\), \(Q:C_S^\vee\to C_T^\vee\) with
\[
C.\mathrm{value}=\operatorname{target}\circ(P\otimes Q)\circ\operatorname{source}
\qquad(\texttt{hC}).
\]
It states \(C.\mathrm{value}(\operatorname{chart}_S(a\otimes b))=\operatorname{target}(Pa\otimes Qb)\).
The proof evaluates `hC`, cancels the source chart against its inverse and applies
`TensorProduct.map_tmul`.

`CValueChartCoefficientStatement` states, and `cValueChartCoefficient` proves, the following.
For every unitary character \(z\), every `CExtensionAt` \(C\) at \(z\) and all linear maps
\(P\), \(Q\) as above satisfying `hC`, all \(a\in C_S\), \(b\in C_S^\vee\) and every \(m\),
\[
\operatorname{lowerCoeff}_z\bigl(C.\mathrm{value}(\operatorname{chart}_S(a\otimes b))\bigr)(m)
 =\lambda_\gamma\int_{K'}\Bigl\langle
   (\kappa^\vee_{T,\sigma z_1})^{-1}\bigl(\delta(Q b)\bigr)(k),\
   \kappa_{T,\sigma z_1}^{-1}\bigl(P a\bigr)(km)\Bigr\rangle\,d\kappa'(k).
\]
Here the pairing is `smoothDualPairing` of the twist of \(A_s\) by \(\sigma(z_1)\), the
functions are evaluated by `Induction.eval`, and \(\kappa'\) is the Haar probability
`CompactInduction.measure` on the lower compact open subgroup \(K'\).

The proof has three steps. `cValue_chartS_tmul` writes the value as
\(\operatorname{target}(Pa\otimes Qb)\). `cCompactTargetMap_tmul` writes the latter as
\(\lambda_\gamma\) times the lower product chart at \(1\) of \(Pa\otimes\delta(Qb)\), and
`linearMap_locallyConstant_smul_apply` moves the scalar out of the coefficient. Finally,
`coefficientMap_comp_compactProductChart` on the lower group, with the lower unimodularity and
the modulus of the lower parabolic, evaluates the coefficient. Its left side is by definition
`lowerCompactCoefficient`. This definitional step needs a raised heartbeat limit.

## The coefficient-tensor form

Write `compactTensor z` for `rationalCompactCoefficientTensorEquiv` at \(z\), the identification
of the source compact product picture with the coefficient tensors \(V\otimes\widetilde V\) of
the induced representation \(V\) of the twist representative
`unitaryOrbitTwistRepresentative`. `compactTensor_symm_tmul` states that
\((\texttt{compactTensor}\ z)^{-1}(v\otimes\ell)=\operatorname{chart}_S\bigl(\kappa_{S}(v)\otimes
\kappa^\vee_{S}(E(\ell))\bigr)\). Here \(\kappa_S\) and \(\kappa^\vee_S\) are the source compact
pictures at the unramified character of \(z\) and \(E\) is the integral dual equivalence of the
source. It is the second generic lemma with \(w=1\).

`CValueTensorCoefficientStatement` states, and `cValueTensorCoefficient` proves, the following.
Take \(z\), \(C\), \(P\), \(Q\) and `hC` as in the chart form, \(v\) in the induced
representation of the twist representative, \(\ell\) in its smooth dual, and a lower rational
point \(m\). Then
\[
\operatorname{lowerCoeff}_z\bigl(C.\mathrm{value}((\texttt{compactTensor}\ z)^{-1}(v\otimes\ell))\bigr)(m)
 =\lambda_\gamma\int_{K'}\Bigl\langle
   (\kappa^\vee_{T,\sigma z_1})^{-1}\bigl(\delta(Q\,\kappa^\vee_S(E(\ell)))\bigr)(k),\
   \kappa_{T,\sigma z_1}^{-1}\bigl(P\,\kappa_S(v)\bigr)(km)\Bigr\rangle\,d\kappa'(k).
\]
It is the chart form applied to \(a=\kappa_S(v)\), \(b=\kappa^\vee_S(E(\ell))\) after
`compactTensor_symm_tmul`. Both statements carry the local instance
`locallyCompactSpace_standardParabolicPoints_rootSet` needed to state the compact tensor
equivalence.

## Whole-operator continuations

The maps \(P\) and \(Q\) can be any operators that factor the value of \(C\) as in `hC`. One
source of such a factorization is a pair of whole-operator continuations of the two signed
compact factors. The section variables \(p\) and \(q\) are rational continuation data
(`RationalOperatorContinuationData`). \(p\) continues the positive compact factor
`cFactorOnCompact` (for \(\zeta'\) and `outerCentralizer_pos`) on the transported interior
\(\Omega\) of the joint convergence domain `cDomain`. \(q\) continues the negative compact factor
(for the contragredient, \(-\zeta'\) and `outerCentralizer_neg`) on \(\Omega^{-1}\).
`cValueCoefficient_subset_pos` and `cValueCoefficient_subset_neg` give the inclusions
\(\Omega\subseteq D_+\) and \(\Omega^{-1}\subseteq D_-\) into the two convergence regions, which
these data require.

`cValueTensorCoefficient_of_continuations` assumes `hp : x_z ∈ p.regularRegion` and
`hq : x_z⁻¹ ∈ q.regularRegion`. It states the formula of `CValueTensorCoefficientStatement` with
\(P\) the operator `p.continuedOperator ⟨x_z, hp⟩` and \(Q\) the operator
`q.continuedOperator ⟨x_z⁻¹, hq⟩`. The factorization `hC` for these two operators is
`cExtensionAt_value_eq_signedTensor`.

## Source

Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d’après Harish-Chandra*,
J. Inst. Math. Jussieu 2 (2003), registered as `waldspurger-2003-plancherel`. On printed
p. 288, V.1 defines the coefficient map \(E^G_P\) on
\(L(\omega,P)=I_{P\times P}^{G\times G}(E\otimes\check E)\) by
\(E^G_P(v\otimes\check v)(g)=\langle\pi(g)v,\check v\rangle\). For a Levi subgroup \(M'\) it
defines the map \(E^{P'}_{P}\) induced by functoriality from the coefficient map \(E^{M'}_{P}\)
of the lower group. On printed p. 289 the c-function \(c_{P'|P}(s,\omega)\) is defined on pure
tensors as \(\gamma(G|M')^{-1}\) times the tensor product of two intertwining operators applied
after the translation \(\lambda(s)\). Proposition V.1.1 (printed p. 289) states
\[
(E^G_P\psi)^{w,\mathrm{Ind}}_{P'}=\sum_s E^{P'}_{M'\cap s\cdot P}\bigl(c_{P'|P}(s,\omega)\psi\bigr).
\]
Its proof, on printed p. 290, evaluates the term with index \(s\) on \(v\otimes\check v\) at a
point \((g_1,g_2)\) and obtains
\(\gamma(G|M')^{-1}\langle\pi_s(m')(\pi(g_1)v)_s,(\check\pi(g_2)\check v)_s\rangle\) for
\(m'\in M'\). At \((g_1,g_2)=(1,1)\) this is the lower coefficient \(E^{M'}_{M'\cap s\cdot P}\)
of the c-function value on \(v\otimes\check v\), which the formulas above compute.

In the Library, the value of `CExtensionAt` lies in the compact picture of the lower product
induction. `lowerCompactCoefficient` is the probability-normalized coefficient map of the lower
group, the counterpart of \(E^{M'}_{M'\cap s\cdot P}\). The compact realizations are those of
IV.1 (printed pp. 276–277). The formulas use the compact continuation of
`RationalWeakExpansionCValueTensor`, the probability normalization of
`CompactNormalizedInductionDuality`, and the coefficient evaluation of
`CompactProductChartCoefficient`. This integral formulation, with an arbitrary factorization
`hC` in place of the specific intertwining operators, is the Library's own.
