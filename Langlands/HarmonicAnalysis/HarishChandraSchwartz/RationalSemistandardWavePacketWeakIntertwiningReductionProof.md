# Proof of the reduction of the regularized weak intertwining expansion

The theorem `commonLeviRegularizedWeakIntertwiningReduction` proves
`CommonLeviRegularizedWeakIntertwiningReductionStatement`. Assume the pointwise
Weyl expansion (6), `CommonLeviWeakTermIntertwiningExpansionStatement`, and the
convergence statement IV.2.1, `CommonLeviRegularizedFullDomainStatement`. Then
the regularized weak inner integral has the intertwining expansion of
Waldspurger VI.4.1(ii), equation (9). The one-summand integral is
`integral_oppositeIntegrand` in
`RationalSemistandardWavePacketWeakIntertwiningIntegral`. This module adds the
identification of the regularizing factor, the change of compact and radical,
and the finite sum.

## Glue lemmas

- `coe_projection_congr`. Let \(P_1 = M_1 U_1\) and \(P_2 = M_2 U_2\) be
  semidirect decompositions with \(M_1\le M_2\) and \(U_1\le U_2\). Then the
  Levi projections of a common point agree.
- `Langlands.Jacquet.closedRestrictCharacter_congr`. The modulus of conjugation on a closed
  subgroup depends only on the subgroup and on the conjugating element.
- `coe_parameterTransport_modulusParameter`. The regularizing parameter
  `modulusParameter χ ψ hψ hG ε`, transported to the Levi of \(\chi\), takes at
  \(m\) the value \(\delta_\psi(m)^\varepsilon\). Here \(\delta_\psi\) is the
  modulus of conjugation on the radical of \(\psi\). The proof unfolds
  `parameterTransport` and uses `coe_realPowerCharacter`.
- `iwasawaModulus_rpow_eq_parameterTransport`. Let \(\psi\) and \(\theta\) have
  the same parabolic and radical, and let \(\chi\) and \(\theta\) have the same
  Levi. Write a point as \(pk\), with \(p\) in the parabolic and \(k\in K\). Then
  the \(\varepsilon\)-th power of the Iwasawa modulus of \(\theta\) at \(pk\) is
  the transported regularizing parameter at the Levi projection of \(p\). The
  proof writes the modulus as the square of the spherical weight
  (`sourceIwasawaModulus_eq_weight_sq`). It evaluates the weight at \(pk\) by
  `iwasawaWeight_mul`, using that the modulus is trivial on the compact group
  \(P\cap K\) (`sourceIwasawaCharacter_compact`). It then compares the two Levi
  projections by the two lemmas above.
- `integral_subgroupCompactOpenHaar_congr` and
  `integrable_subgroupCompactOpenHaar_congr`. For the source-normalized Haar
  measure `subgroupCompactOpenHaar`, the integral and the integrability of
  \(u\mapsto f(u)\) depend only on the compact open subgroup, the closed
  subgroup and \(f\). Any two Borel measurable structures on the subgroup agree.

## One Weyl summand

`integral_weakIntertwiningSummandFiber`. Fix a component \(t\), an index \(q\)
with the same literal Levi, a lift \(n\), a representative \(A\), \(v\), \(m\)
and \(\varepsilon>0\). Assume `CommonLeviRegularizedFullDomainStatement`, and
let \(K\) be the compact of \(t\), with an Iwasawa factorization along the
opposite parabolic \(\bar P'\). Then
\[
u\longmapsto \delta_{\bar P'}(m_{\bar P'}(u))^{\varepsilon}\,
 \texttt{weakIntertwiningSummandFiber}(n, A, v, m, u)
\]
is integrable on the radical \(U'\) of \(q\) for
`subgroupCompactOpenHaar K hK (radical q)`. Its integral is the density-free
regularized coefficient `regularizedWeakIntertwiningFiber` of the summand, the
summand of `commonLeviRegularizedWeakIntertwiningTerm`.

The proof applies `integral_oppositeIntegrand` to the following data:

- the opposite parabolic presentation \(\bar P'\) and the target presentation
  \(P'\) of the regularized weak intertwining term, the conjugated inducing
  representation \(B_g\) and its unitary parameter \(z_g\);
- the regularizing parameter \(t_w\), which is `modulusParameter` at
  \(\varepsilon\), with \(z_g t_w\) in the full domain by the convergence
  statement;
- \(\delta_\varepsilon(u) = \delta_{\bar P'}(m_{\bar P'}(u))^\varepsilon\), the
  power of `oppositeIwasawaModulus`.

The radical of \(\bar P'\) is the opposite radical of the presentation of \(q\).
The proof shows this with `CocharacterPresentation.radical_eq` and
`groupHom_neg_cocharacter_comp`, and likewise for the parabolic. So
`DynamicOppositeStandardIntertwining.radical_inf_oppositeRadical` gives
\(\bar U'\cap U' = 1\). `iwasawaModulus_rpow_eq_parameterTransport`, with
\(\theta\) the inverse cocharacter of the presentation of \(q\), gives the
transformation property of \(\delta_\varepsilon\). Both the summand and the
regularized coefficient are \(\gamma^{-1}\) times the corresponding generic
expressions, so the constant comes out of the integral. The radical of \(q\) is
the radical of its presenting cocharacter, and the integral is moved there by
the congruence lemmas.

## The expansion

`commonLeviRegularizedWeakIntertwiningReduction`. Fix the data of the target and
an orbit point \(\omega\) in the conull set given by (6), and let
\(\varepsilon>0\). The inner integral is the integral over \(U'\) of
\(\delta_{\bar P'}(m_{\bar P'}(u))^\varepsilon\,\mu(\omega)\) times the weak
term. By (6) the weak term is the finite Weyl sum of the summands, at the
representative selected from \(\omega\). The proof distributes the factors over
the sum and exchanges the finite sum with the integral by
`integral_finsetSum`. Each summand is integrable by
`integral_weakIntertwiningSummandFiber`, applied with
\((d\,t).\mathrm{compact} = K\) from `SourceCompactCompatibility`. The density
comes out of each integral, and the same lemma evaluates each integral as the
regularized weak intertwining term.

Source. J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003): Proposition IV.2.1,
printed p. 284; VI.4.1(ii), printed pp. 309–312, equations (6), (7) and (9).
[DOI 10.1017/S1474748003000082](https://doi.org/10.1017/S1474748003000082)
