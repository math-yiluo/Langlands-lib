# The inverse specialization of normalized Weyl operators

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
the scalars of \(\ell(w,\pi_\lambda)\) and \(\ell(w^{-1},w\pi_\lambda)\).

## Statement

`NormalizedInverseStatement.{u, v} : Prop` quantifies over a locally compact
non-archimedean group `G`, a complex vector space `V`, parabolic decompositions
`D, E : Parabolic G` (the paper's \(P\), \(P'\)), Weyl lifts `a : Lift D E`,
`b : Lift E D`, `w : Lift D D` (the paper's \(w\), \(w^{-1}\) and the identity)
with `p : LiftProduct a b w` (so `w.rep = b.rep * a.rep * p.z` with `p.z`
central in `D.M`), a representation `π : Representation ℂ D.M V`, same-Levi
families `R : SameLeviFamily D.M π` and `R' : SameLeviFamily E.M (a.act π)`
(module `Langlands.Endoscopy.GenericIntertwining.SameLeviFamily`), and scalars
`κ₁ κ₂ : ℂ`. It assumes

- `w.rep = 1`, so \(\tilde b\tilde a\,z=1\);
- `R.Multiplicative`, and `R Q Q f = f` for every `Q : LeviParabolic D.M` and
  every section `f`, that is, \(R_{Q|Q}(\pi)=1\);
- `SameLeviFamily.Conjugates a R R'`: \(L(\tilde a)\circ R_{Q'|Q}(\pi)=
  R'_{\tilde aQ'\tilde a^{-1}|\tilde aQ\tilde a^{-1}}(a\pi)\circ L(\tilde a)\);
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

- The conclusion compares values in `V`: the composite lands in `I_D(b(aπ))`,
  whose sections, like those of `I_D(π)`, are functions `G → V`, while
  `b.act (a.act π)` equals `π` only propositionally.
- With `R`, `R'` Arthur's normalized same-Levi operators at a purely imaginary
  \(\lambda\) and `κ₁`, `κ₂` the scalars of \(\ell(w,\pi_\lambda)\) and
  \(\ell(w^{-1},w\pi_\lambda)\), this is
  \(R_{P'}(w^{-1},w\pi_\lambda)\circ R_P(w,\pi_\lambda)=1\). The hypotheses are
  inputs, as for `NormalizedProductStatement` (module
  `Langlands.Endoscopy.GenericIntertwining.NormalizedProductStatement`), of
  which this statement is a specialization combined with
  `NormalizedIdentityStatement`.
- The composite in the other order is covered by the same statement applied
  to `b : Lift E D`, `a : Lift D E`, a lift `w' : Lift E E` with
  `w'.rep = 1` and `LiftProduct b a w'`, and the representation `aπ` of `E.M`.
- A `Lift` conjugates the whole Levi factor (field `carries`), so the statement
  covers Weyl elements with such representatives.
