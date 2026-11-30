# Vector form of the continued compact factors

The module `RationalWeakExpansionCValueContinuedPairs` writes the lower coefficient of a c-value
at a unitary character \(z\) as an integral over a compact open subgroup \(K'\) of the lower
ambient group. The integrand pairs two sections of lower induced representations. They are
obtained from the continued compact factors `cFactorContinuedOnCompact` and the fixed compact
charts. This module expresses both sections through vectors of normalized induced
representations. The positive section is the image of the source vector under the descended
map `cFactorOfMap` of the positive continued intertwiner `cFactorContinuedIntertwiner`, with
explicit equivalences of representations before and after it. The negative section is the same
for the smooth functional and the negative continued intertwiner. These are the vectors
\(v_s\) and \(\check v_s\) of the proof of Waldspurger's Proposition V.1.1.

The transports are stated as equivalences of representations (`Representation.Equiv`), not as
bare linear maps. Functorial constructions such as Jacquet functors can therefore be applied
to them.

## Twist congruence and dual charts

The section `TwistCongr` is in namespace `Langlands.Plancherel`. Its data are a locally compact
nonarchimedean group \(G\), a semidirect decomposition \(P=M\ltimes U\) with \(U\) and \(P\)
closed, a compact open subgroup \(K\) with \(G=PK\), a family \(\nu\) of continuous characters
\(M\to\mathbb R_{>0}^\times\), a continuous Levi projection and a smooth representation \(A\)
of \(M\). Write \(A_z\) for the twist of \(A\) by an unramified character \(z\), \(N\) for
normalized induction from \(P\) (`normalizedInductionFunctor`) and \(\kappa_z\) for the compact
chart `unramifiedNormalizedInductionCompactEquiv` of \(N(A_z)\).

- `unramifiedTwistCongrEquiv hzw`: for \(z=w\), the equivalence \(A_z\cong A_w\) that is the
  identity on the carrier. `inducedTwistCongrEquiv hzw` is its normalized induction
  \(N(A_z)\cong N(A_w)\), the identity on functions.
- `unramifiedNormalizedInductionCompactEquiv_twistCongr`: \(\kappa_w\) of the transport of \(f\)
  is \(\kappa_z(f)\). `unramifiedNormalizedInductionCompactEquiv_symm_twistCongr`:
  \(\kappa_w^{-1}(\kappa_z f)\) is the transport of \(f\).
- `inducedDualTwistEquiv z` is the normalized induction of `normalizedDualTwistEquiv`, an
  equivalence \(N((A_z)^\vee)\cong N((A^\vee)_{z^{-1}})\).
  `normalizedDualCompactEquiv_eq` states, by definition, that the dual compact chart
  `normalizedDualCompactEquiv` at \(z\) is \(\kappa_{z^{-1}}\) for \(A^\vee\) after
  `inducedDualTwistEquiv z`.
- `dualTwistComparison e hw`: for an equivalence \(e:A'\cong A^\vee\) and \(w'=w^{-1}\), the
  equivalence \(A'_{w'}\cong(A_w)^\vee\) built from the congruence along \(w'=w^{-1}\), the
  twist of \(e\) by \(w^{-1}\) (`twistEquiv`) and the inverse of `normalizedDualTwistEquiv`.
- `normalizedDualCompactEquiv_symm_comparison`: the inverse dual compact chart at \(w\), applied
  to the transport by \(e\) (`compactInductionPictureEquiv`) of \(\kappa_{w'}(f)\), is the
  normalized induction of `dualTwistComparison e hw` at \(f\). After moving the chart to the
  other side, both sides have the same value at every \(k\in K\), by `apply_symm_apply` of
  `normalizedDualTwistEquiv`.

## One continued factor in charts

The section `Chart` (namespace `Langlands.HarishChandraSchwartz.WeakExpansion`) has the data of
`cFactorContinuedOnCompact`: a continued pair \(p\) for the auxiliary pair of parabolic
subgroups, a parameter \(y\) whose auxiliary parameter lies in the regular region of \(p\), and
a compact open subgroup \(K'\) of the lower ambient group with an Iwasawa decomposition.

`cFactorContinuedOnCompact_chart` takes a linear map \(P\) with
`hP : cFactorContinuedOnCompact … p y hy K' hK' hPK' = P` and a vector \(f\) of the normalized
induction of the twist of \(B\) by \(\Phi y\). It states
\(P(\kappa_M f)=\kappa_s(\mathrm{lowerEq}(F^c f))\). Here \(\kappa_M\) and \(\kappa_s\) are
the compact charts of the original and the lower normalized inductions, \(\mathrm{lowerEq}\) is
the normalized induction of `twistPullbackEquiv`, and \(F^c\) is `cFactorOfMap` of
`cFactorContinuedIntertwiner`. It is `cFactorContinuedOnCompact_eq` applied to
\(\kappa_M f\). The factor enters through the variable \(P\), so the statement does not
contain the continued factor inside the compact charts.

## Vector transports

The section `Vector` has the data of `cFactorContinuedIntertwiner` for the two signed factors.
These are a connected reductive group with a maximal split torus, a generic cocharacter, the
root subsets `I`, `I'`, a standard cocharacter \(\zeta\) for `I`, a normalizer lift `n` with
`hn`, a standard cocharacter \(\zeta'\) for `I'` and a compact open \(K\) with an Iwasawa
decomposition. There are also an irreducible admissible representation \(\pi\) of the standard
Levi \(M_1\) and a compact open \(K'\) of the lower ambient group \(M'\) with an Iwasawa
decomposition for the lower parabolic. Write \(\Phi\) for `unramifiedCharactersHomeomorph` of
`leviRationalPointHomeomorph`, \(\sigma\) for `lowerUnramifiedCharacterConjugation`,
\(e_s\) for `lowerLeviConjugation` and \(A_s\) for the pullback of \(\pi\) along \(e_s^{-1}\).
For a unitary unramified character \(z\) of \(M_1\), \(z_1\) is the underlying unramified
character and \(x_z=\Phi^{-1}(z_1)\) the transported parameter. The representation `induced z`
is the normalized induction of the twist representative `unitaryOrbitTwistRepresentative`
of \(\pi\) by \(z\); its inducing representation is the twist \(\pi_z\).

- `leviParameter_apply_symm`: \(\Phi(x_z)=z\); `leviParameter_apply_symm_inv`:
  \(\Phi(x_z^{-1})=z^{-1}\); `lowerParameter_apply_symm_inv`:
  \(\sigma(\Phi(x_z^{-1}))=(\sigma z)^{-1}\).
- `vectorSourceEquiv z` (\(E_+\)): \(N(\pi_z)\cong N(\pi_{\Phi x_z})\), the identity on
  functions (`inducedTwistCongrEquiv` along \(z=\Phi x_z\)).
- `vectorLowerEquiv z` (\(T_+\)): from the normalized induction along the parabolic of the lower
  cocharacter of the pullback along \(e_s^{-1}\) of \(\pi_{\Phi x_z}\) to the normalized
  induction of \((A_s)_{\sigma z}\). It is the normalized induction of `twistPullbackEquiv` at
  \(\Phi x_z\) followed by the congruence along \(\sigma(\Phi x_z)=\sigma z\). Its target is
  Waldspurger's lower induced representation \(I^{M'}_{M'\cap s\cdot P}(s(\pi\otimes z))\).
- `vectorDualSourceEquiv z` (\(E_-\)): from the smooth dual of \(N(\pi_z)\) to
  \(N((\pi^\vee)_{\Phi(x_z^{-1})})\). It composes the integral duality
  \((N(\pi_z))^\vee\cong N((\pi_z)^\vee)\) of the compact picture over \(K\)
  (`CompactInduction.integralDualEquiv`), then `inducedDualTwistEquiv` at \(z\),
  \(N((\pi_z)^\vee)\cong N((\pi^\vee)_{z^{-1}})\), and the congruence along
  \(z^{-1}=\Phi(x_z^{-1})\).
- `vectorDualLowerEquiv z` (\(T_-\)): from the lower normalized induction of the pullback of
  \((\pi^\vee)_{\Phi(x_z^{-1})}\) to that of \(((A_s)_{\sigma z})^\vee\). It is the normalized
  induction of `twistPullbackEquiv` for \(\pi^\vee\) at \(\Phi(x_z^{-1})\) followed by the
  normalized induction of `dualTwistComparison` for the inverse \(\delta_0\) of
  `contragredientPullbackIso` (the pullback of \(\pi^\vee\) is the smooth dual of \(A_s\)) along
  `lowerParameter_apply_symm_inv`.
- The lemmas `vectorSourceEquiv_apply`, `vectorLowerEquiv_apply`,
  `vectorDualSourceEquiv_apply` and `vectorDualLowerEquiv_apply` unfold the four equivalences
  on vectors.

Let \(\kappa_{S,z}\) be the compact chart of \(N(\pi_z)\) and \(\kappa^\vee_{S,z}\) the dual
compact chart `normalizedDualCompactEquiv` of \(N((\pi_z)^\vee)\), the normalized induction of
the smooth dual of \(\pi_z\). Let \(\kappa_{T,w}\), \(\kappa^\vee_{T,w}\) be the lower compact
charts of \(N((A_s)_w)\) and \(N(((A_s)_w)^\vee)\), \(\delta\) the coefficient transport by
\(\delta_0\) (`compactInductionPictureEquiv`) and
\(E:(N(\pi_z))^\vee\cong N((\pi_z)^\vee)\) the integral duality
`CompactInduction.integralDualEquiv` over \(K\). It takes a smooth functional on \(N(\pi_z)\) into
the domain of \(\kappa^\vee_{S,z}\).

- `cFactorContinued_vector_pos`: let \(p_+\) be a continued pair of the positive factor
  (\(\zeta'\), `outerCentralizer_pos`, \(\pi\)) whose regular region contains the auxiliary
  parameter of \(x_z\). Let \(P\) be a linear map equal to its continued compact factor at
  \(x_z\). Then for \(v\in N(\pi_z)\)
  \[
  \kappa_{T,\sigma z}^{-1}\bigl(P(\kappa_{S,z}v)\bigr)=T_+\bigl(F^c_+(E_+v)\bigr),
  \]
  with \(F^c_+\) the descended map `cFactorOfMap` of the positive continued intertwiner. The
  proof moves \(\kappa_{S,z}\) to \(\kappa_{S,\Phi x_z}\)
  (`unramifiedNormalizedInductionCompactEquiv_twistCongr`), applies
  `cFactorContinuedOnCompact_chart`, and moves \(\kappa_{T,\sigma\Phi x_z}\) back to
  \(\kappa_{T,\sigma z}\) (`unramifiedNormalizedInductionCompactEquiv_symm_twistCongr`).
- `cFactorContinued_vector_neg`: let \(p_-\) be a continued pair of the negative factor
  (\(-\zeta'\), `outerCentralizer_neg`, \(\pi^\vee\)) whose regular region contains the
  auxiliary parameter of \(x_z^{-1}\). Let \(Q\) be a linear map equal to its continued compact
  factor at \(x_z^{-1}\). Then for \(\ell\) in the smooth dual of \(N(\pi_z)\)
  \[
  (\kappa^\vee_{T,\sigma z})^{-1}\bigl(\delta(Q(\kappa^\vee_{S,z}(E\ell)))\bigr)
    =T_-\bigl(F^c_-(E_-\ell)\bigr).
  \]
  The proof uses `normalizedDualCompactEquiv_eq` with the twist congruence on the source side,
  `cFactorContinuedOnCompact_chart`, and `normalizedDualCompactEquiv_symm_comparison` on the
  target side.

## The lower coefficient in vector form

The section `Coefficient` has the data of `CExtensionAt`. The compact subgroup \(K'\) is
`lowerK PM` of a lower density package `PM`, with `lowerK_isCompact` and
`lowerPackage_iwasawa`. `cValueTensorCoefficient_vectorForm` has the hypotheses of
`cValueTensorCoefficient_of_continuedPairs` without \(P\), \(Q\), `hP` and `hQ`. These are a
split component `sc`, the premise that the compact subgroup of `PM` is `leviSchemeCompact` of
\(K\) for `I'`, a unitary character \(z\), an extension \(C\) at \(z\), pairs \(p_+\), \(p_-\)
as above, \(v\), \(\ell\) and a lower point \(m\). It states
\[
\operatorname{lowerCoeff}_z\bigl(C.\mathrm{value}((\texttt{compactTensor}\ z)^{-1}(v\otimes\ell))\bigr)(m)
 =\lambda_\gamma\int_{K'}\bigl\langle A_-(k),\ A_+(km)\bigr\rangle\,d\kappa'(k),
\]
with \(A_+=T_+(F^c_+(E_+v))\), \(A_-=T_-(F^c_-(E_-\ell))\), \(\lambda_\gamma\) the inverse of
`RationalDynamicSource.gammaReal` of \(\zeta'\), \(\kappa'\) the Haar probability measure
`CompactInduction.measure` of \(K'\), and \(\langle\ ,\ \rangle\) the smooth dual pairing of
\((A_s)_{\sigma z}\). The proof names the two continued compact factors \(P\), \(Q\), applies
`cValueTensorCoefficient_of_continuedPairs`, and replaces the two sections by
`cFactorContinued_vector_pos` and `cFactorContinued_vector_neg` under the integral (`congrArg₂`).

## Source

Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d’après Harish-Chandra*,
J. Inst. Math. Jussieu 2 (2003), registered as `waldspurger-2003-plancherel`. In the proof of
Proposition V.1.1 (printed p. 289) the vectors
\(v_s(m')=\delta_{P'}(m')^{-1/2}(J_{P_s|s\cdot P}(s\omega)\lambda(s)v)(m')\) and
\(\check v_s(m')=\delta_{\bar P'}(m')^{-1/2}(J_{\tilde P_s|s\cdot P}(s\check\omega)\lambda(s)\check v)(m')\)
are vectors of \(I^{M'}_{M'\cap s\cdot P}sE\) and \(I^{M'}_{M'\cap s\cdot P}s\check E\). Here
\(P_s=(M'\cap s\cdot P)U'\) and \(\tilde P_s=(M'\cap s\cdot P)\bar U'\) (printed p. 288), so the
negative operator has target \(\tilde P_s\). In the Library the negative factor is built with
the outer cocharacter \(-\zeta'\) and `outerCentralizer_neg`. Its auxiliary parabolic is the
extension of \(M'\cap s\cdot P\) by the radical \(\bar U'\) of \(-\zeta'\)
(`RationalWeakExpansionAuxiliaryParabolics`), that is \(\tilde P_s\). On
printed p. 290 the definition of \(c_{P'|P}(s,\omega)\) gives
\(\varphi_s(m')=\gamma(G|M')^{-1}\langle\pi_s(m')(\pi(g_1)v)_s,(\check\pi(g_2)\check v)_s\rangle\).
The intertwining operators at \(\omega\) are the rational continuations of IV.1 (printed
pp. 276–277).

In the Library the descended map `cFactorOfMap` of the continued intertwiner plays the role of
\(v\mapsto v_s\), read through the equivalences \(E_\pm\), \(T_\pm\). The theorem
`cValueTensorCoefficient_vectorForm` is the per-index evaluation of printed p. 290 at
\(g_1=g_2=1\), with the pairing of the lower induced representation written as the compact
integral over \(K'\). The equivalences \(E_\pm\), \(T_\pm\) and the chart comparisons are the
Library's own bookkeeping between its fixed compact pictures and the twisted induced
representations.
