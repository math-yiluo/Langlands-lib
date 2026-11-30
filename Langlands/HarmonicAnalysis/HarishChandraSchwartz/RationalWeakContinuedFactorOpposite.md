# The opposite component map of the continued weak-expansion factors

In the proof of Waldspurger's Proposition V.1.1, the map \(\check v\mapsto\check v_s\) is built from
the negative continued intertwining operator at a Weyl index \(s\). It factors through the
Jacquet module of the smooth dual along the opposite parabolic \(\bar P'\), and the quotient
map is \(M'\)-invariant (assertion (1)). This module constructs that descent for the
continued factors of the Library. The target is the smooth dual of the lower induced
representation, not the lower induced representation of the smooth dual. The two are identified by
the \(K'\)-integral pairing of the compact picture, so on the class of a functional \(\ell\)
the map is the functional \(w\mapsto\int_{K'}\langle A_-(k),w(k)\rangle\,dk\), where \(A_-\)
is the Library's form of \(\check v_s\). The main
definition is `oppositeContinuedFactor`. Its value on classes is `oppositeContinuedFactor_mk`,
and `oppositeContinuedFactor_ne_zero` states that it is nonzero.

## Normalized Jacquet modules and characters

The section `JacquetLevi` is in namespace `Langlands.Aubert.General`. Its data are a locally
compact nonarchimedean group \(G\), a closed subgroup \(U\) and a subgroup \(M\) normalizing
\(U\). Write \(\delta^{1/2}\) for the closed half modulus `HaarModulus.closedHalfCharacter` of
\(U\) on \(M\).

- `closedHalfCharacter_mul_closedInverseHalfCharacter`: the closed half modulus and the closed
  inverse half modulus `HaarModulus.closedInverseHalfCharacter` multiply to \(1\) at every
  \(m\in M\).
- `normalizedJacquetFunctor_mk_levi`: for a smooth representation \(A\) of \(G\), the class
  of \(A(m)v\) in the normalized Jacquet module `normalizedJacquetFunctor U M` is
  \(\delta^{1/2}(m)\) times the normalized action of \(m\) on the class of \(v\).
- `closedHalfCharacter_eq_of_restrict_eq_inv`: let \(d:H\to\mathbb R_{>0}^\times\) be a
  character of a group \(H\). If the closed restricted modulus
  `HaarModulus.closedRestrictCharacter` at \(m\) equals \(d(h)^{-1}\), then \(\delta^{1/2}(m)\)
  equals `Jacquet.inverseHalfCharacter d h`, that is \(d(h)^{-1/2}\).

## Descent of a covariant linear map

The section `TwistedLift` (same namespace) works with a representation \(\rho\) of a group
\(G\) on \(V\), subgroups \(N\), \(M\) with \(M\) normalizing \(N\), a character
\(\chi:M\to\mathbb C^\times\) and a representation \(\sigma\) of \(M\) on \(W\).

- `inv_character_smul_of_eq_smul`: if \(x=\chi(m)\,y\), then \(\chi^{-1}(m)\,x=y\).
- `twistedLiftIntertwining`: let \(L:V\to W\) be linear with \(L\circ\rho(n)=L\) for
  \(n\in N\) and \(\chi(m)\,L(\rho(m)v)=\sigma(m)L(v)\) for \(m\in M\). Then \(L\) descends
  (`Jacquet.lift`) to an intertwiner from `Jacquet.characterTwistedAction ρ N M hMN χ` to
  \(\sigma\). That action is the action of \(M\) on the \(N\)-coinvariants of \(V\) by
  \(\chi(m)\rho(m)\).
- `twistedLiftIntertwining_mk`: the descended intertwiner sends the class of \(v\) to
  \(L(v)\), by definition. `twistedLiftIntertwining_ne_zero`: it is nonzero as soon as
  \(L(v)\ne0\) for some \(v\).
- `exists_mem_mul_of_exists`: a factorization \(g=qk\) with \(q\), \(k\) elements of the
  subgroups \(P\), \(K\) gives one with \(q\in P\), \(k\in K\). It converts an Iwasawa
  hypothesis stated with subtypes into the form `CompactInduction.integralDualEquiv` takes.

## Smooth duals along an isomorphism of groups

The section `DualPullback` (same namespace) takes a representation \(\rho\) of a topological
group \(G\) and an isomorphism of topological groups \(e:H\cong G\).

- `smoothDualPullbackLinearEquiv ρ e`: the smooth dual of \(\rho\) is the smooth dual of the
  pullback \(\rho\circ e\), with the same underlying functionals
  (`isSmoothVector_dual_comp_continuousMulEquiv_iff`). `smoothDualPullbackLinearEquiv_val`
  records that the underlying functional is unchanged.
- `smoothDualPullbackLinearEquiv_map`: the identification carries the smooth contragredient of
  \(\rho\) at \(e(h)\) to the smooth contragredient of \(\rho\circ e\) at \(h\).

## Covariance of the descended map on vectors

The section `Descent` (namespace `Langlands.HarishChandraSchwartz.WeakExpansion`) has the data
of `cFactorOfMap` in the module `RationalWeakContinuedFactorJacquet`. These are an outer
cocharacter \(\alpha\) with \(\theta\) the composite of \(\alpha\) and the torus embedding, and
a proof `hα` that the centralizer of \(\theta\) is the standard Levi of `I'`. They also include
a smooth representation \(B\) of the standard Levi \(M_1\) and an intertwiner \(J\) between the
two auxiliary Levi-normalized inductions of the conjugate of \(B\). The map `cFactorOfMap`
composes, in this order, the translation, the input normalization, \(J\), the inverse output
normalization, the restriction and the stage change.

- `standardLeviPoints_eq_levi`: the standard Levi points of `I'` are the Levi points
  `DynamicOppositeStandardIntertwining.levi θ` of the outer cocharacter.
- `pointEquiv_symm_standardLevi`: on a standard Levi point \(m\), the inverse of the point
  identification `RepresentedDynamicTransport.pointEquiv` of the centralizer of \(\theta\) is
  the inverse of `leviRationalPointHomeomorph`.
- `cFactorOfMap_radical`: `cFactorOfMap` is invariant under the radical
  `radical θ` of the outer parabolic.
- `cFactorOfMap_levi`: for \(m\) in the Levi of \(\theta\),
  \[
  \mathrm{cFactorOfMap}(\rho(m)v)=\delta_\theta^{1/2}(m)\cdot\rho_L\bigl(e^{-1}(m)\bigr)\,
  \mathrm{cFactorOfMap}(v),
  \]
  with \(\rho\) the action of the source normalized induction of \(B\), \(\delta_\theta^{1/2}\)
  the closed half modulus of `radical θ` and \(\rho_L\) the action of the lower normalized
  induced representation. Here \(e\) is the point identification of the
  previous item. Both lemmas start from `cFactorJacquetHomOfMap_mk`: the stage change sends the
  value of `cFactorJacquetHomOfMap` on the class of \(v\) to `cFactorOfMap` at \(v\). They then
  use the relations of the Jacquet classes (`normalizedJacquetFunctor_mk_levi` for the Levi) and
  the equivariance of `cFactorJacquetHomOfMap` and of the stage change.

## The opposite component map

The section `Opposite` has the data of the negative factor in the module
`RationalWeakExpansionCValueVectorForm`. These are a standard cocharacter \(\zeta'\) for `I'`,
a compact open subgroup \(K\) with an Iwasawa decomposition and an irreducible admissible
representation \(\pi\) of \(M_1\). There is also a compact open subgroup \(K'\) of the lower
ambient group \(M'\) meeting every coset of the lower parabolic. Notation:

- \(\bar N\) is `standardOppositeUnipotentPoints` of `I'`, the points of \(\bar U'\), and
  \(M_{\mathrm{std}}\) is `standardLeviPoints` of `I'`.
- \(\delta_N\) is `standardRadicalModulus` of `I'`, the modulus \(\delta_{P'}\) of \(U'(F)\) on
  \(M_{\mathrm{std}}\). The inverse half character `Jacquet.inverseHalfCharacter δN` is
  \(\delta_{P'}^{-1/2}\).
- For a unitary unramified character \(z\) of \(M_1\), `induced z` is the normalized induction
  of the twist representative of \(\pi\) by \(z\), and \(x_z\) is the transported parameter.
- \(\tau(z)\) is the normalized induction, along the parabolic of the lower cocharacter, of
  \((A_s)_{\sigma z}\). This is the twist by \(\sigma z\) of the pullback \(A_s\) of \(\pi\) along
  \(e_s^{-1}\), and \(\tau(z)\) is made a representation of \(M_{\mathrm{std}}\) through the inverse of
  `leviRationalPointHomeomorph`. It is Waldspurger's
  \(I^{M'}_{M'\cap s\cdot P}(s(\pi\otimes z))\) as a representation of the standard Levi
  points.
- \(p\) is a continued pair of the negative factor (\(-\zeta'\), `outerCentralizer_neg`,
  \(\pi^\vee\)) whose regular region contains the auxiliary parameter of \(x_z^{-1}\).
  \(F^c_-\) is `cFactorOfMap` of the continued intertwiner `cFactorContinuedIntertwiner` of
  \(p\) at \(x_z^{-1}\), and \(E_-\), \(T_-\) are `vectorDualSourceEquiv` and
  `vectorDualLowerEquiv`.

The declarations:

- `standardOppositeUnipotentPoints_eq_radical_neg`: \(\bar N\) is the radical of the negated
  cocharacter \(-\zeta'\). It combines `Jacquet.standardOppositeUnipotentPoints_eq_dynamic`
  with `groupHom_neg_comp_eq_oppositeCocharacter`.
- `closedHalfCharacter_neg_eq`: at \(m\in M_{\mathrm{std}}\), the closed half modulus of the
  radical of \(-\zeta'\) is \(\delta_{P'}(m)^{-1/2}\), which is \(\delta_{\bar P'}(m)^{1/2}\).
  `Jacquet.closedRestrictCharacter_congr` moves the restricted modulus from \(\bar N\) to that
  radical. `standardOppositeRadicalModulus_eq_inv` identifies it with \(\delta_N^{-1}\), and
  `closedHalfCharacter_eq_of_restrict_eq_inv` takes the square root.
- `lowerDualEquiv z` (\(E_L\)): the integral duality `CompactInduction.integralDualEquiv` over
  \(K'\) for the lower parabolic. It is an equivalence of representations of \(M'(F)\) from the
  smooth contragredient of the normalized induction of \((A_s)_{\sigma z}\) to the normalized
  induction of \(((A_s)_{\sigma z})^\vee\). Its inputs are the unimodularity of \(M'(F)\)
  (`rationalReductiveUnimodularity`), the modular character of the lower parabolic
  (`DynamicInducedOrbit.parabolic_modularCharacter_eq`) and the admissibility of the twist of
  `lowerRepresentation`.
- `oppositeLowerEquiv z`: a linear equivalence from the lower normalized induction of the
  pullback of \((\pi^\vee)_{\Phi(x_z^{-1})}\), the target of \(F^c_-\), to the smooth dual of
  \(\tau(z)\). It applies \(T_-\), then \(E_L^{-1}\), then `smoothDualPullbackLinearEquiv` along
  the inverse of `leviRationalPointHomeomorph`. `oppositeLowerEquiv_apply` unfolds it.
  `oppositeLowerEquiv_levi` states that it carries the action at the inverse image of
  \(m\in M_{\mathrm{std}}\) to the smooth contragredient of \(\tau(z)\) at \(m\).
- `oppositeDualMap z p hp`: the linear map from the smooth dual of `induced z` to the smooth
  dual of \(\tau(z)\). It applies \(E_-\), then \(F^c_-\), then `oppositeLowerEquiv z`;
  `oppositeDualMap_apply` unfolds it.
  - `oppositeDualMap_radical`: the map is invariant under the smooth contragredient of
    `induced z` at points of \(\bar N\), by the equivariance of \(E_-\) and
    `cFactorOfMap_radical`.
  - `oppositeDualMap_levi`: for \(m\in M_{\mathrm{std}}\), the image of
    \(\check\rho(m)\ell\) is \(\delta_{P'}(m)^{-1/2}\) times the smooth contragredient of
    \(\tau(z)\) at \(m\) applied to the image of \(\ell\). The proof chains `cFactorOfMap_levi`,
    `pointEquiv_symm_standardLevi`, `oppositeLowerEquiv_levi` and `closedHalfCharacter_neg_eq`.
- `oppositeContinuedFactor z p hp hMN`: for any proof `hMN` that \(M_{\mathrm{std}}\)
  normalizes \(\bar N\), the intertwiner
  \[
  \mathrm{characterTwistedAction}\bigl(\check\rho,\ \bar N,\ M_{\mathrm{std}},\ (\delta_{P'}^{-1/2})^{-1}\bigr)
    \longrightarrow \tau(z)^\vee,
  \]
  where \(\check\rho\) is the smooth contragredient of `induced z` and \(\tau(z)^\vee\) is
  the smooth contragredient of \(\tau(z)\). The source is the coinvariants of the smooth dual
  under \(\bar N\), with \(m\) acting by \(\delta_{P'}(m)^{1/2}\check\rho(m)\). This is the
  normalized Jacquet module of the smooth dual along \(\bar P'\), since
  \(\delta_{\bar P'}^{-1/2}=\delta_{P'}^{1/2}\) on \(M'\). It is `twistedLiftIntertwining` of
  `oppositeDualMap`. The covariance hypothesis comes from `oppositeDualMap_levi` and
  `inv_character_smul_of_eq_smul`.
- `oppositeContinuedFactor_mk_eq`: on the class of \(\ell\) the map is `oppositeDualMap` at
  \(\ell\), by definition.
- `oppositeContinuedFactor_mk`: for \(\ell\) in the smooth dual of `induced z` and \(w\) in the
  normalized induction of \((A_s)_{\sigma z}\),
  \[
  \bigl(\mathrm{oppositeContinuedFactor}(\mathrm{class\ of\ }\ell)\bigr)(w)
   =\int_{K'}\bigl\langle A_-(k),\ w(k)\bigr\rangle\,d\kappa'(k),
  \]
  with \(A_-=T_-(F^c_-(E_-\ell))\), \(\kappa'\) the Haar probability measure
  `CompactInduction.measure` of \(K'\), and \(\langle\ ,\ \rangle\) the smooth dual pairing of
  \((A_s)_{\sigma z}\). The section \(A_-\) is the one in `cValueTensorCoefficient_vectorForm`.
  The proof is `CompactInduction.integralDualEquiv_pairing` together with
  \(E_L(E_L^{-1}A_-)=A_-\).
- `oppositeContinuedFactor_ne_zero`: the map is nonzero. The carrier of \(\pi\) is nontrivial
  (`Langlands.CuspidalSupport.QuasicuspidalEmbedding.nontrivial_of_isIrreducible`), hence so is that of \(\pi^\vee\)
  (`nontrivial_contragredient`). So \(F^c_-\) has a nonzero value
  (`exists_cFactorOfMap_continued_ne_zero`), \(E_-\) is surjective, `oppositeLowerEquiv` is
  injective, and `twistedLiftIntertwining_ne_zero` applies.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d’après
Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), registered as `waldspurger-2003-plancherel`.
On printed p. 288 the operator \(c_{P'|P}(s,\omega)\) is defined with the parabolic subgroups
\(P_s=(M'\cap s\cdot P)U'\) and \(\tilde P_s=(M'\cap s\cdot P)\bar U'\). On printed p. 289 its
negative part is \(J_{\tilde P_s|s\cdot P}(s\check\omega)\lambda(s)\). The proof of
Proposition V.1.1 (printed p. 289) sets
\(\check v_s(m')=\delta_{\bar P'}(m')^{-1/2}(J_{\tilde P_s|s\cdot P}(s\check\omega)\lambda(s)\check v)(m')\),
a vector of \(I^{M'}_{M'\cap s\cdot P}s\check E\). Assertion (1) says that
\(\check v\mapsto\check v_s\) factors through the Jacquet module of \(\check V\) along
\(\bar P'\) and gives an \(M'\)-invariant map, which is nonzero by Proposition IV.2.2. On
printed pp. 289–290 the pairing \(\langle v_s,\check v_s\rangle\) is the
\(M'\)-invariant pairing of \(I^{M'}_{M'\cap s\cdot P}sE\) with
\(I^{M'}_{M'\cap s\cdot P}s\check E\).

In the Library the descended map `cFactorOfMap` of the negative continued intertwiner, read
through \(E_-\) and \(T_-\), plays the role of \(\check v\mapsto\check v_s\), as in the module
`RationalWeakExpansionCValueVectorForm`. The normalizing factor \(\delta_{\bar P'}(m')^{-1/2}\)
is reflected in the covariance `oppositeDualMap_levi` with scalar
\(\delta_{P'}(m)^{-1/2}=\delta_{\bar P'}(m)^{1/2}\). The descent is to the ordinary Jacquet
module of the smooth dual, normalized along \(\bar P'\). The target is the smooth dual of
\(I^{M'}_{M'\cap s\cdot P}s(\pi\otimes z)\), with the pairing written as the compact integral
over \(K'\) (`CompactInduction.integralDualEquiv`). The nonvanishing follows the Library's
route through `exists_cFactorOfMap_continued_ne_zero` in the module
`RationalWeakContinuedFactorNonvanishing`, not Proposition IV.2.2.
