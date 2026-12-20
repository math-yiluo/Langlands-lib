# Multiplicativity of normalized Weyl operators at a fixed parameter

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Proposition 1.7.2 (p. 25) and its proof in §A.6 (pp. 151–154). For Weyl
elements \(w_1\colon M_1\to M_2\) and \(w_2\colon M_2\to M_3\) and parabolic
subgroups \(P_i\) with Levi factors \(M_i\), Proposition 1.7.2 asserts
\[
R_{P_1}(w_2w_1,\pi_\lambda)=R_{P_2}(w_2,w_1\pi_\lambda)\circ R_{P_1}(w_1,\pi_\lambda).
\]
§A.6 writes \(R_{P_1}(w,\pi_\lambda)=\ell(w,\pi_\lambda)\circ R_{w^{-1}P_2|P_1}(\pi_\lambda)\)
and computes
\[
\begin{aligned}
R_{P_2}(w_2,w_1\pi_\lambda)\circ R_{P_1}(w_1,\pi_\lambda)
&=\ell(w_2,w_1\pi_\lambda)\circ R_{w_2^{-1}P_3|P_2}(w_1\pi_\lambda)\circ\ell(w_1,\pi_\lambda)\circ R_{w_1^{-1}P_2|P_1}(\pi_\lambda)\\
&=\ell(w_2,w_1\pi_\lambda)\circ\ell(w_1,\pi_\lambda)\circ R_{w_1^{-1}w_2^{-1}P_3|w_1^{-1}P_2}(\pi_\lambda)\circ R_{w_1^{-1}P_2|P_1}(\pi_\lambda)\\
&=\ell(w_2w_1,\pi_\lambda)\circ R_{(w_2w_1)^{-1}P_3|P_1}(\pi_\lambda),
\end{aligned}
\]
using compatibility of the same-Levi operators with conjugation, Lemma A.6.1
\(\ell(w_2w_1,\pi_\lambda)=\ell(w_2,w_1\pi_\lambda)\circ\ell(w_1,\pi_\lambda)\), and the
multiplicativity of the same-Levi operators (Arthur, *The endoscopic
classification of representations*, Proposition 2.3.1, (2.3.9), p. 83).

## Statement

`NormalizedProductStatement.{u, v} : Prop` quantifies over a locally compact
non-archimedean group `G`, a complex vector space `V`, parabolic
decompositions `D, E, F : Parabolic G` (the paper's \(P_1,P_2,P_3\)), Weyl lifts
`a : Lift D E`, `b : Lift E F`, `w : Lift D F` (the paper's \(w_1\), \(w_2\),
\(w_2w_1\)) with `p : LiftProduct a b w` (so `w.rep = b.rep * a.rep * p.z` with
`p.z` central in `D.M`), a representation `π : Representation ℂ D.M V`, a
same-Levi family `R : SameLeviFamily D.M π`, a same-Levi family
`R' : SameLeviFamily E.M (a.act π)` and scalars `κ₁ κ₂ κ : ℂ`. It assumes

- `R.Multiplicative`: \(R_{Q''|Q}=R_{Q''|Q'}\circ R_{Q'|Q}\) for all `Q, Q', Q''`
  with Levi factor `D.M`;
- `SameLeviFamily.Conjugates a R R'`: \(L(\tilde a)\circ R_{Q'|Q}(\pi)=
  R'_{\tilde aQ'\tilde a^{-1}|\tilde aQ\tilde a^{-1}}(a\pi)\circ L(\tilde a)\) for all
  `Q, Q'` with Levi factor `D.M` and their transports by `a`;
- `p.LeftCocycle p.transports_pullback b.transports_pullback
  w.transports_pullback π κ₁ κ₂ κ`: on \(I_{\tilde w^{-1}F\tilde w}(\pi)\),
  \[
  \kappa\,L(\tilde w)=\mathrm{cast}\circ\kappa_2L(\tilde b)\circ\kappa_1L(\tilde a),
  \]
  where \(\kappa_1L(\tilde a)\) acts from \(I_{\tilde w^{-1}F\tilde w}(\pi)\) to
  \(I_{\tilde b^{-1}F\tilde b}(a\pi)\) (the transport
  `p.transports_pullback`, module
  `Langlands.Endoscopy.GenericIntertwining.SameLevi`) and `cast` is
  `F.map (p.cast π)`, which identifies \(b(a\pi)\) with \(w\pi\) and does not
  change values (`LiftProduct.cast`, module
  `Langlands.Endoscopy.GenericIntertwining.LeftNormalized`). This is the form
  of Lemma A.6.1 on the parabolic where it is used.

Its conclusion is
```
w.normalizedOperator π R κ =
  (F.map (p.cast π)).comp
    ((b.normalizedOperator (a.act π) R' κ₂).comp (a.normalizedOperator π R κ₁))
```
with `Lift.normalizedOperator` from
`Langlands.Endoscopy.GenericIntertwining.SameLeviFamily`, that is,
\[
\kappa L(\tilde w)\circ R_{\tilde w^{-1}F\tilde w|D}(\pi)
=\mathrm{cast}\circ\bigl(\kappa_2L(\tilde b)\circ R'_{\tilde b^{-1}F\tilde b|E}(a\pi)\bigr)
\circ\bigl(\kappa_1L(\tilde a)\circ R_{\tilde a^{-1}E\tilde a|D}(\pi)\bigr).
\]
With `R`, `R'` Arthur's normalized same-Levi operators at the parameter
\(\lambda\) and `κ₁, κ₂, κ` the scalars of \(\ell(w_1,\pi_\lambda)\),
\(\ell(w_2,w_1\pi_\lambda)\), \(\ell(w_2w_1,\pi_\lambda)\), this is
Proposition 1.7.2 at \(\lambda\).

## Notes

- The statement concerns one fixed representation `π`, so it applies at each
  parameter \(\lambda\) where the operators are defined (for instance on the
  imaginary axis, where Arthur's normalized operators are analytic). It says
  nothing about meromorphic continuation in \(\lambda\).
- Multiplicativity is assumed only for the family of `π`, and compatibility
  with conjugation only for the first lift `a`; the family `R'` is used only
  through its operator \(R'_{\tilde b^{-1}F\tilde b|E}\).
- The three hypotheses are not proved here for any actual classical group;
  each is an input: Arthur's Proposition 2.3.1 for the first, conjugation of
  same-Levi integrals (`SameLeviConjugationStatement`) together with equality
  of normalizing scalars for the second, and Lemma A.6.1 for the third.
- A `Lift` conjugates the whole Levi factor (field `carries`), so the statement
  covers Weyl elements with such representatives.
