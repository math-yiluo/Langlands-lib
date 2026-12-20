# Multiplicativity of normalized Weyl operators from the instances used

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
&=\ell(w_2w_1,\pi_\lambda)\circ R_{(w_2w_1)^{-1}P_3|P_1}(\pi_\lambda).
\end{aligned}
\]
The second line uses compatibility of the same-Levi operators with
conjugation by \(w_1\), for the pair \(w_1^{-1}P_2\), \((w_2w_1)^{-1}P_3\). The
third line uses Lemma A.6.1,
\(\ell(w_2w_1,\pi_\lambda)=\ell(w_2,w_1\pi_\lambda)\circ\ell(w_1,\pi_\lambda)\),
and the multiplicativity of the same-Levi operators (Arthur, *The endoscopic
classification of representations*, Proposition 2.3.1, (2.3.9), p. 83) for
the triple \(P_1\), \(w_1^{-1}P_2\), \((w_2w_1)^{-1}P_3\), all in
\(\mathcal P(M_1)\).

## Statement

`NormalizedProductOnStatement.{u, v} : Prop` quantifies over a locally compact
non-archimedean group `G`, a complex vector space `V`, parabolic
decompositions `D, E, F : Parabolic G` (the paper's \(P_1,P_2,P_3\)), Weyl lifts
`a : Lift D E`, `b : Lift E F`, `w : Lift D F` (the paper's \(w_1\), \(w_2\),
\(w_2w_1\)) with `p : LiftProduct a b w` (so `w.rep = b.rep * a.rep * p.z` with
`p.z` central in `D.M`), a representation `π : Representation ℂ D.M V`, a
same-Levi family `R : SameLeviFamily D.M π`, a same-Levi family
`R' : SameLeviFamily E.M (a.act π)` (module
`Langlands.Endoscopy.GenericIntertwining.SameLeviFamily`) and scalars
`κ₁ κ₂ κ : ℂ`. Write `a.pullback`, `w.pullback`, `b.pullback` for the
decompositions \(\tilde a^{-1}E\tilde a\), \(\tilde w^{-1}F\tilde w\) (Levi factor
`D.M`) and \(\tilde b^{-1}F\tilde b\) (Levi factor `E.M`). It assumes

- `(R a.pullback w.pullback).comp (R D.toLevi a.pullback) = R D.toLevi w.pullback`:
  \[
  R_{\tilde w^{-1}F\tilde w|\tilde a^{-1}E\tilde a}(\pi)\circ R_{\tilde a^{-1}E\tilde a|D}(\pi)
  =R_{\tilde w^{-1}F\tilde w|D}(\pi);
  \]
- `(p.transports_pullback.left π 1).comp (R a.pullback w.pullback) =
  (R' E.toLevi b.pullback).comp (a.transports_pullback.left π 1)`:
  \[
  L(\tilde a)\circ R_{\tilde w^{-1}F\tilde w|\tilde a^{-1}E\tilde a}(\pi)
  =R'_{\tilde b^{-1}F\tilde b|E}(a\pi)\circ L(\tilde a),
  \]
  where `a.transports_pullback` and `p.transports_pullback` record that
  \(\tilde a\) conjugates \(\tilde a^{-1}E\tilde a\) onto `E` and
  \(\tilde w^{-1}F\tilde w\) onto \(\tilde b^{-1}F\tilde b\) (module
  `Langlands.Endoscopy.GenericIntertwining.SameLevi`), and `left π 1` is the
  left translation \(L(\tilde a)\) between the induced representations;
- `p.LeftCocycle p.transports_pullback b.transports_pullback
  w.transports_pullback π κ₁ κ₂ κ` (module
  `Langlands.Endoscopy.GenericIntertwining.LeftNormalized`): on
  \(I_{\tilde w^{-1}F\tilde w}(\pi)\),
  \[
  \kappa\,L(\tilde w)=\mathrm{cast}\circ\kappa_2L(\tilde b)\circ\kappa_1L(\tilde a),
  \]
  where `cast` is `F.map (p.cast π)`, which identifies \(b(a\pi)\) with
  \(w\pi\) and does not change values. This is Lemma A.6.1 on the parabolic
  where it is used.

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

- A `LeviParabolic M` (module
  `Langlands.Endoscopy.GenericIntertwining.LeftNormalized`) is any semidirect
  decomposition \(P=M\ltimes N\) of a subgroup \(P\) of `G` with \(N\) closed,
  not only a parabolic subgroup in \(\mathcal P(M)\); for instance
  \(P=M\), \(N=\{1\}\), whose induction is the full smooth induction
  \(\mathrm{Ind}_M^G\). Arthur's operators are defined only on
  \(\mathcal P(M)\), so for an actual family the condition
  `SameLeviFamily.Multiplicative` (all triples of decompositions) is not
  available. This statement therefore assumes only the multiplicativity
  instance and the conjugation instance that the computation applies; for
  actual parabolic decompositions `D`, `E`, `F` and Weyl representatives, the
  decompositions involved lie in \(\mathcal P(M_1)\) and
  \(\mathcal P(M_2)\).
- Each hypothesis is an instance of the corresponding hypothesis of
  `NormalizedProductStatement` (module
  `Langlands.Endoscopy.GenericIntertwining.NormalizedProductStatement`):
  `R.Multiplicative` at `D.toLevi`, `a.pullback`, `w.pullback`, and
  `SameLeviFamily.Conjugates a R R'` at these transports. So this statement
  implies that one.
- The statement concerns one fixed representation `π`, so it applies at each
  parameter \(\lambda\) where the operators are defined. It says nothing about
  meromorphic continuation in \(\lambda\).
- The three hypotheses are not proved here for any actual classical group;
  each is an input: Arthur's Proposition 2.3.1 for the first, conjugation of
  same-Levi integrals (`SameLeviConjugationStatement`) together with equality
  of normalizing scalars for the second, and Lemma A.6.1 for the third.
