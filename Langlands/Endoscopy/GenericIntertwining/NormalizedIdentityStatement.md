# The identity specialization of normalized Weyl operators

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.7
(p. 24) and §A.6 (p. 151); Arthur, *The endoscopic classification of
representations*, §2.3 (pp. 80–83).

The normalized operator of a Weyl element \(w\colon M\to M'\) is
\(R_P(w,\pi_\lambda)=\ell(w,\pi_\lambda)\circ R_{w^{-1}P'|P}(\pi_\lambda)\) with
\(\ell(w,\pi_\lambda)=\lambda(w)^{-1}\epsilon(1/2,\pi_\lambda,\rho^\vee_{w^{-1}P'|P},\psi_F)\,L(\tilde w)\).
For the identity element of \(W(M,M)\) with \(P'=P\) the Tits lift is \(1\),
\(\lambda(1)=1\), the representation \(\rho_{P|P}\) is zero so its
\(\epsilon\)-factor is \(1\), and the same-Levi operator \(R_{P|P}(\pi_\lambda)\) is
the identity (Arthur's \(J_{P|P}\) is an integral over a point and
\(r_{P|P}=1\)). Hence \(R_P(1,\pi_\lambda)=1\). The paper uses this without
comment; it is the identity specialization of Proposition 1.7.2.

## Statement

`NormalizedIdentityStatement.{u, v} : Prop` quantifies over a locally compact
non-archimedean group `G`, a complex vector space `V`, a parabolic
decomposition `D : Parabolic G`, a Weyl lift `x : Lift D D`, a representation
`π : Representation ℂ D.M V` and a same-Levi family
`R : SameLeviFamily D.M π` (module
`Langlands.Endoscopy.GenericIntertwining.SameLeviFamily`). It assumes

- `x.rep = 1`;
- `R Q Q f = f` for every `Q : LeviParabolic D.M` and every section `f` of
  `I_Q(π)`, that is, \(R_{Q|Q}(\pi)=1\).

Its conclusion is that for every section `f` of `I_D(π)` and every `g : G`,
```
D.eval (x.act π) (x.normalizedOperator π R 1 f) g = D.eval π f g,
```
that is, \((R_D(x,\pi)f)(g)=f(g)\) for the normalized operator
\(R_D(x,\pi)=L(\tilde x)\circ R_{\tilde x^{-1}D\tilde x|D}(\pi)\) with scalar `1`.

## Notes

- The conclusion compares values in `V`. The target `I_D(xπ)` and the source
  `I_D(π)` are different types, because `x.act π` is `π` composed with
  conjugation by `x.rep⁻¹`, which equals `π` only propositionally when
  `x.rep = 1`; both kinds of sections are functions `G → V`, and the statement
  says that the operator does not change them.
- The parabolic `x.pullback`, \(\tilde x^{-1}D\tilde x\), equals `D` only
  propositionally, so the hypothesis on `R` is used through this equality.
- The scalar is `1`, the value of the paper's
  \(\lambda(1)^{-1}\epsilon(1/2,\pi_\lambda,\rho^\vee_{P|P},\psi_F)\).
