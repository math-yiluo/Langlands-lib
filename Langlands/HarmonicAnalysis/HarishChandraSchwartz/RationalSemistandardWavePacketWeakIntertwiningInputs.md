# Inputs of the intertwining expansion of the regularized weak integral

This module defines the Weyl summands of the weak term before integration over
the radical. It also states two propositions which, with the integral of one
summand, give `CommonLeviRegularizedWeakIntertwiningExpansionStatement`: the
pointwise expansion (6) of Waldspurger VI.4.1(ii), and the convergence of the
standard intertwining integral at the regularized parameter (Waldspurger
IV.2.1). The module states both propositions and proves neither.

## The integrand of one summand

Fix a cocharacter \(\chi\) with Levi \(M\), two parabolic presentations \(P\),
\(P'\) of \(M\) in a compact open subgroup \(K\), a smooth representation
\(A\) of \(M\) and an unramified parameter \(z\).

- `inducedEvalAt` is evaluation at a point \(x\) of \(G(F)\) of the normalized
  induction of \(A\otimes z\) along the parabolic of \(P\).
- `oppositeDualValue` is the second factor of the opposite coefficient used by
  `commonLeviRegularizedWeakIntertwiningTerm`. It composes the functional-preserving
  identification of the dual factor with the induction of the contragredient at
  \(z^{-1}\), the operator from the parabolic of \(P\) to that of \(P'\) at
  \(z^{-1}\) selected in `RationalSemistandardWavePacketWeakIntertwiningTerm`,
  and evaluation at the identity.
- `oppositeIntegrand z w m x`: write the tensor \(w\) of the coefficient fiber
  as a sum of pure tensors \(e\otimes\check e\) of induced vectors, and send each
  to the coefficient at \(m\) of the pair \(e(x)\otimes \check e'\), where
  \(\check e'\) is `oppositeDualValue` of \(\check e\).

The opposite coefficient in `RationalSemistandardWavePacketWeakIntertwiningTerm`
differs from this only in its first factor. There, at a parameter
\(z_\varepsilon\), the first factor is the standard intertwining integral
\(J_{P'|P}(z_\varepsilon)e\), evaluated at the identity.

## The Weyl summand

`weakIntertwiningSummandFiber n A hi v m x` uses the same data as the regularized
weak intertwining term at the lift \(n\) of a Weyl class and the representative
\(A\). These data are the opposite parabolic \(\bar P'\), the target parabolic
\(P'\) of \(q\), the conjugated unitary inducing representation \(B_g\), its
unitary parameter \(z_g\), the normalized comparison value of the section
\(v\), and the constant \(\gamma\). The definition is
\[
\gamma^{-1}\,c\bigl(e_s(x)\otimes \check e'_s\bigr)(m),
\]
that is, \(\gamma^{-1}\) times `oppositeIntegrand` at the point \(x\).
`commonLeviWeakIntertwiningSummand hi n v m ω u` is this value for the
representative selected from the orbit point \(\omega\) by
`GlobalSynthesis.componentOrbitPoint_surjective`, at the point \(u\) of the
radical \(U'\) of \(q\). The representative is selected exactly as in
`commonLeviRegularizedWeakIntertwiningTerm`.

If \(z_g\delta_{\bar P'}^{\varepsilon}\) lies in the full convergence domain,
then integrating \(\delta_{\bar P'}(m_{\bar P'}(u))^{\varepsilon}\) times this
summand over \(U'\) gives the regularized weak intertwining term. This is
Waldspurger's (9).

## The two statements

`CommonLeviRegularizedFullDomainStatement` is the convergence input. Take a
component \(t\), an index \(q\) with the same literal Levi, a lift \(n\), a
representative \(A\) and \(\varepsilon>0\). Then the parameter
\(z_g\,\delta_{\bar P'}^{\varepsilon}\) (with `modulusParameter`, the modulus
character of \(\bar P'\) on the Levi raised to the power \(\varepsilon\)) lies in
`pairFullDomainRegion` for the integral from \(\bar P'\) to \(P'\) and the
representation \(B_g\). In Waldspurger's setting the inducing representation is
a square-integrable representation twisted by a unitary character, hence
tempered of finite length. Since \(\delta_{\bar P'}\) is strictly positive on the
coroots of the roots of \(\bar P'\), Proposition IV.2.1 states that
\(J_{P'|\bar P'}\) at this parameter is given by convergent integrals.

`CommonLeviWeakTermIntertwiningExpansionStatement` is the pointwise expansion.
It assumes the hypotheses of
`CommonLeviRegularizedWeakIntertwiningExpansionStatement`. For a section \(v\)
and a Levi point \(m\) it gives one conull set of orbit points \(\omega\) on
which, for every \(u\in U'\),
\[
\texttt{commonLeviWeakTerm}(\omega,u)
 = \sum_{s\in W}\texttt{commonLeviWeakIntertwiningSummand}(s,\omega,u),
\]
summing over the finite Weyl conjugacy quotient with the given lifts.

In Waldspurger both sides of (6) carry the Plancherel density \(\mu(\omega)\):
\[
\mu(\omega)\bigl[(E^G_P\psi_\omega)_w,\operatorname{Ind}_{\bar P'}(k_{\bar P'}(u'),1)\bigr](m\,m_{\bar P'}(u'))
 = \sum_{s\in W(G|M)}\mu(\omega)\,[e(s,\omega,u')](m\,m_{\bar P'}(u')),
\]
with
\(e(s,\omega,u')=E^{\bar P'}_M(c_{\bar P'|P}(s,\omega)\psi_\omega)(k_{\bar P'}(u'),1)\).
The weak term `commonLeviWeakTerm` at \(u\) is the weak constant term of the
right translate by \(u\), and it carries no density. By the Iwasawa law of the
normalized induction (printed p. 309),
\[
\mu(\omega)\cdot\texttt{commonLeviWeakTerm}(\omega,u)
 = \delta_{\bar P'}(m_{\bar P'}(u))^{1/2}\cdot
 \bigl(\text{left side of (6) at } u'=u\bigr).
\]
On the right, the summand is \(\gamma^{-1}\) times the coefficient at \(m\) of
\(e_s(u)\otimes\check e'_s\). Here \(e_s(u)\) is the value at \(u\) of the
induced vector of the first factor, and \(\check e'_s\) is `oppositeDualValue`
of the second factor. The coefficient is \(\check e'_s\) applied to
\(B_g(m)\,e_s(u)\), so the Levi action at \(m\) comes before the dual value. The
transformation law of the normalized induction relates \(e_s(u)\) to
\(e_s(k_{\bar P'}(u))\). It gives the factor
\(\delta_{\bar P'}(m_{\bar P'}(u))^{1/2}\) and moves \(m_{\bar P'}(u)\) into the
Levi argument, as in the \(s\)-th term on the right of (6).

The density-free form of (6) at \(G\)-regular orbit points is Proposition
V.1.1, and the statement here specializes it. Corollary V.2.3 states that
\(\omega\mapsto\mu(\omega)e(s,\omega,u')\) is regular, which extends the
density-weighted equation (6) to every orbit point. The statement here asks only
for the density-free identity on a conull set of orbit points.

Source. J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003): Proposition IV.2.1,
printed p. 284; VI.4.1(ii), printed pp. 310–312, equations (6) and (9).
[DOI 10.1017/S1474748003000082](https://doi.org/10.1017/S1474748003000082)
