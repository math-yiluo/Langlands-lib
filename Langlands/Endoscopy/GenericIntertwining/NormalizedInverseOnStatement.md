# The inverse specialization of normalized Weyl operators from the instances used

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Proposition 1.7.2 (p. 25) and §A.6 (pp. 151–154). Applying
\[
R_P(w'w,\pi_\lambda)=R_{P'}(w',w\pi_\lambda)\circ R_P(w,\pi_\lambda)
\]
to \(w'=w^{-1}\in W(M',M)\) and \(P''=P\), and using \(R_P(1,\pi_\lambda)=1\),
gives
\[
R_{P'}(w^{-1},w\pi_\lambda)\circ R_P(w,\pi_\lambda)=1 .
\]
The Tits lift of \(w^{-1}\) need not be \(\tilde w^{-1}\): the two differ by the
central element \(z(w^{-1},w)\) of §A.6, which Lemma A.6.1 compensates through
the scalars of \(\ell(w,\pi_\lambda)\) and \(\ell(w^{-1},w\pi_\lambda)\). The
§A.6 computation for this pair uses the multiplicativity of the same-Levi
operators only for the triple \(P\), \(w^{-1}P'\), \(P\), that is, Arthur's
\(R_{P|w^{-1}P'}(\pi_\lambda)\circ R_{w^{-1}P'|P}(\pi_\lambda)=R_{P|P}(\pi_\lambda)=1\)
(*The endoscopic classification of representations*, Proposition 2.3.1,
(2.3.9), p. 83), and the compatibility with conjugation by \(w\) only for the
pair \(w^{-1}P'\), \(P\).

## Statement

`NormalizedInverseOnStatement.{u, v} : Prop` quantifies over a locally
compact non-archimedean group `G`, a complex vector space `V`, parabolic
decompositions `D, E : Parabolic G` (the paper's \(P\), \(P'\)), Weyl lifts
`a : Lift D E`, `b : Lift E D`, `w : Lift D D` (the paper's \(w\), \(w^{-1}\) and
the identity) with `p : LiftProduct a b w` (so `w.rep = b.rep * a.rep * p.z`
with `p.z` central in `D.M`), a representation `π : Representation ℂ D.M V`,
same-Levi families `R : SameLeviFamily D.M π` and
`R' : SameLeviFamily E.M (a.act π)` (module
`Langlands.Endoscopy.GenericIntertwining.SameLeviFamily`), and scalars
`κ₁ κ₂ : ℂ`. Write `a.pullback`, `w.pullback`, `b.pullback` for the
decompositions \(\tilde a^{-1}E\tilde a\), \(\tilde w^{-1}D\tilde w\) (Levi factor
`D.M`) and \(\tilde b^{-1}D\tilde b\) (Levi factor `E.M`). It assumes

- `w.rep = 1`, so \(\tilde b\tilde a\,z=1\) and `w.pullback` has the subgroups
  of `D`;
- `(R a.pullback w.pullback).comp (R D.toLevi a.pullback) = R D.toLevi w.pullback`:
  \(R_{\tilde w^{-1}D\tilde w|\tilde a^{-1}E\tilde a}(\pi)\circ R_{\tilde a^{-1}E\tilde a|D}(\pi)
  =R_{\tilde w^{-1}D\tilde w|D}(\pi)\);
- `R D.toLevi D.toLevi f = f` for every section `f` of `I_D(π)`, that is,
  \(R_{D|D}(\pi)=1\);
- `(p.transports_pullback.left π 1).comp (R a.pullback w.pullback) =
  (R' E.toLevi b.pullback).comp (a.transports_pullback.left π 1)`:
  \(L(\tilde a)\circ R_{\tilde w^{-1}D\tilde w|\tilde a^{-1}E\tilde a}(\pi)
  =R'_{\tilde b^{-1}D\tilde b|E}(a\pi)\circ L(\tilde a)\), with the transports
  of module `Langlands.Endoscopy.GenericIntertwining.SameLevi`;
- `p.LeftCocycle p.transports_pullback b.transports_pullback
  w.transports_pullback π κ₁ κ₂ 1` (module
  `Langlands.Endoscopy.GenericIntertwining.LeftNormalized`): on
  \(I_{\tilde w^{-1}D\tilde w}(\pi)\),
  \(L(\tilde w)=\mathrm{cast}\circ\kappa_2L(\tilde b)\circ\kappa_1L(\tilde a)\), the
  Lemma A.6.1 relation with the scalar \(1\) of \(\ell(1,\pi_\lambda)\).

Its conclusion is that for every section `f` of `I_D(π)` and every `g : G`,
```
D.eval (b.act (a.act π))
    (b.normalizedOperator (a.act π) R' κ₂ (a.normalizedOperator π R κ₁ f)) g =
  D.eval π f g,
```
that is,
\(\bigl(\kappa_2L(\tilde b)R'_{\tilde b^{-1}D\tilde b|E}(a\pi)\,\kappa_1L(\tilde a)R_{\tilde a^{-1}E\tilde a|D}(\pi)f\bigr)(g)=f(g)\).

## Notes

- A `LeviParabolic D.M` is any semidirect decomposition \(P=D.M\ltimes N\) of
  a subgroup of `G` with \(N\) closed, for instance \(P=D.M\), \(N=\{1\}\),
  whose induction is the full smooth induction. The hypotheses of
  `NormalizedInverseStatement` (module
  `Langlands.Endoscopy.GenericIntertwining.NormalizedInverseStatement`),
  `R.Multiplicative` together with \(R_{Q|Q}=1\) for every such `Q`, make every
  \(R_{Q'|Q}\) an isomorphism with inverse \(R_{Q|Q'}\); with `Q = D.toLevi`
  and \(Q'=(D.M,\{1\})\) they identify \(I_D(\pi)\) with the full smooth
  induction from `D.M`. For a proper Levi factor of a \(p\)-adic reductive group,
  an unramified character \(\pi\) and a maximal compact subgroup \(K\) with
  \(G=PK\), the \(K\)-invariants of \(I_D(\pi)\) are finite-dimensional, while
  those of the full smooth induction, functions on the infinite set
  \(D.M\backslash G/K\), are not; so those hypotheses fail for actual families.
  The hypotheses here are the instances that the argument uses;
  each is an instance of the corresponding hypothesis there, so this statement
  implies `NormalizedInverseStatement`.
- The conclusion compares values in `V`: the composite lands in `I_D(b(aπ))`,
  whose sections, like those of `I_D(π)`, are functions `G → V`, while
  `b.act (a.act π)` equals `π` only propositionally.
- With `R`, `R'` Arthur's normalized same-Levi operators at a purely imaginary
  \(\lambda\) and `κ₁`, `κ₂` the scalars of \(\ell(w,\pi_\lambda)\) and
  \(\ell(w^{-1},w\pi_\lambda)\), this is
  \(R_{P'}(w^{-1},w\pi_\lambda)\circ R_P(w,\pi_\lambda)=1\). The hypotheses are
  inputs, as for `NormalizedProductOnStatement` (module
  `Langlands.Endoscopy.GenericIntertwining.NormalizedProductOnStatement`), of
  which this statement is a specialization combined with
  `NormalizedIdentityOnStatement`.
- The composite in the other order is covered by the same statement applied
  to `b : Lift E D`, `a : Lift D E`, a lift `w' : Lift E E` with
  `w'.rep = 1` and `LiftProduct b a w'`, and the representation `aπ` of `E.M`.
