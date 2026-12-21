# Products of normalized Weyl operators for p-adic classical groups

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Proposition 1.7.2 (p. 25) and its proof in Appendix A, §A.6 (pp. 151–156).
For Weyl elements \(w_1\colon M_1\to M_2\) and \(w_2\colon M_2\to M_3\), the
proposition states
\[
R_{P_1}(w_2w_1,\pi_\lambda)=R_{P_2}(w_2,w_1\pi_\lambda)\circ R_{P_1}(w_1,\pi_\lambda).
\]
The proof writes \(R_{P_1}(w_1,\pi_\lambda)=\ell(w_1,\pi_\lambda)\circ
R_{w_1^{-1}P_2|P_1}(\pi_\lambda)\) with
\(\ell(w_1,\pi_\lambda)=\lambda(w_1)^{-1}\epsilon(1/2,\pi_\lambda,\rho^\vee_{w_1^{-1}P_2|P_1},\psi_F)L(\tilde w_1)\).
It combines the cocycle relation of the operators \(\ell\) (Lemma A.6.1) with
the multiplicativity of the same-Levi operators and their compatibility with
conjugation (Arthur, *The endoscopic classification of representations*,
Proposition 2.3.1; Mok, Proposition 3.3.1).

## Statement

`ClassicalProductStatement.{u, v, l, g, d} : Prop` is stated in the setting of
`PadicClassicalStatement` (module
`Langlands.Endoscopy.GenericIntertwining.PadicClassical`), with the same data:
- a p-adic field `F` with a common-closure local-constant system `(e, ε, hε)`,
  an extension `E`, a nontrivial additive character `ψ`, a self-dual measure
  `μ`, a reciprocity lift `w` of \(-1\) and a geometric Frobenius `Φ`;
- a classical diagram `L` of kind `k` and rank `n` of one of the forms
  `Form L`, Levi diagrams `M`, `N`, signed transformations `a`, `b`, and
  weight and orbit-sum paths satisfying `ClassicalWeight.Realizes` and
  `ClassicalFold.Realizes` for the same `a`, `b`;
- parameter data `J : PadicClassical.Parameter ψ w L P` (Weil–Deligne pairs on
  the dual weights, pinned actions, torus point and Levi decompositions);
- a group `G` with a frame `U` realizing `L` at the parabolic decomposition `D`
  over `E.field`, Weyl lifts `r : Lift D D'`, `s : Lift D' D''`,
  `t : Lift D D''`, and a Tits correction `q : ClassicalTits.Correction h a b r s t`
  (module `Langlands.Endoscopy.Classical.TitsProduct`), whose field `q.p` is a
  `LiftProduct r s t`;
- a representation `π` of `D.M` on a complex vector space `V`.

In addition it takes same-Levi families (module
`Langlands.Endoscopy.GenericIntertwining.SameLeviFamily`)
`Rπ : SameLeviFamily D.M π` and `Rπ' : SameLeviFamily D'.M (r.act π)`.

The statement assumes:
- the central character comparison of `PadicClassicalStatement`: for every
  `y` in the split centre of `L`, `π (Frame.eval h y (-1))` acts on `V` as
  the scalar `J.torus y`;
- `(Rπ r.pullback t.pullback).comp (Rπ D.toLevi r.pullback) = Rπ D.toLevi t.pullback`:
  \(R_{\tilde t^{-1}D''\tilde t|\tilde r^{-1}D'\tilde r}(\pi)\circ
  R_{\tilde r^{-1}D'\tilde r|D}(\pi)=R_{\tilde t^{-1}D''\tilde t|D}(\pi)\), the
  instance of Arthur's (2.3.9) for these three decompositions with Levi
  factor `D.M`;
- `(q.p.transports_pullback.left π 1).comp (Rπ r.pullback t.pullback) =
  (Rπ' D'.toLevi s.pullback).comp (r.transports_pullback.left π 1)`:
  \(L(\tilde r)\circ R_{\tilde t^{-1}D''\tilde t|\tilde r^{-1}D'\tilde r}(\pi)
  =R'_{\tilde s^{-1}D''\tilde s|D'}(r\pi)\circ L(\tilde r)\), compatibility with
  conjugation by \(\tilde r\), which carries \(\tilde r^{-1}D'\tilde r\) onto
  `D'` and \(\tilde t^{-1}D''\tilde t\) onto \(\tilde s^{-1}D''\tilde s\) (module
  `Langlands.Endoscopy.GenericIntertwining.SameLevi`).

With `B := J.factors R e ε hε μ Φ` (`PadicClassical.Parameter.factors`), it
concludes the equality of intertwining maps from `D.ind π` to
`D''.ind (t.act π)`:
\[
\texttt{t.normalizedOperator}\ \pi\ R_\pi\ B_{\mathrm{direct}}
=\mathrm{cast}\circ\texttt{s.normalizedOperator}\ (r\pi)\ R'_\pi\ B_{\mathrm{second}}
\circ\texttt{r.normalizedOperator}\ \pi\ R_\pi\ B_{\mathrm{first}},
\]
where `cast` is `D''.map (q.p.cast π)`, which identifies the induced spaces of
`s.act (r.act π)` and `t.act π` without changing values, and
`x.normalizedOperator π R κ` is \(\kappa\,L(\tilde x)\circ R_{\tilde x^{-1}E\tilde x|D}(\pi)\)
(module `Langlands.Endoscopy.GenericIntertwining.LeftNormalized`).

## Notes

- The scalars `B.first`, `B.second` and `B.direct` are products of epsilon
  values at \(1/2\) of the Weil–Deligne pairs of `J`, divided by products of
  rank-one lambda constants, over the inversion sets of the two paths (see the
  page of `PadicClassical`). They are the factors
  \(\lambda(w)^{-1}\epsilon(1/2,\pi_\lambda,\rho^\vee,\psi_F)\) of the source
  when `J` comes from the L-parameter of `π`. The statement holds for every `J`
  satisfying the hypotheses; it does not require `J` to be the L-parameter of
  `π`.
- The two same-Levi hypotheses are the Arthur–Mok inputs of the source, in
  the instances the §A.6 computation uses; this statement does not prove
  them. A `LeviParabolic D.M` is any semidirect decomposition
  \(P=D.M\ltimes N\) with \(N\) closed, and Arthur's operators are defined only
  on parabolic subgroups with Levi factor `D.M`, so only these instances, not
  `SameLeviFamily.Multiplicative` over all decompositions, are available for
  actual families. The
  left cocycle of Lemma A.6.1 is not a hypothesis: it is the conclusion of
  `PadicClassicalStatement`, applied with the pullback transports
  `q.p.transports_pullback`, `s.transports_pullback` and `t.transports_pullback`.
- The statement concerns one representation `π`, that is, one value of the
  parameter \(\lambda\). Regularity of the normalized operators in \(\lambda\) is
  the subject of `NormalizedRegularityStatement`.
- Only p-adic base fields are covered; constructing the frame, lifts,
  correction and parameter data of a particular classical group is a separate
  requirement.
