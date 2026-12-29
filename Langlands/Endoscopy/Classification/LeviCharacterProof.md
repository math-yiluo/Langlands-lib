# Character of normalized induction on an open subgroup

`LocalGroup.inductionCharacter` proves [the character identity for a cut](LeviCharacter.md)
by applying `inductionCharacterOfOrdinary` to the
[ordinary induction trace formula](../SimultaneousTransfer/OrdinaryInductionTraceProof.md)
`ParabolicChart.ordinaryInductionTrace`.

Let $C$ be a cut on an open subgroup $H$ of $L.X$, with parabolic
$P=M\ltimes U$. Let $\sigma$ be a smooth complex representation of $M$.
For a Schwartz–Bruhat function $f$ on $L.X$, put $f_H=f|_H$ (`Cut.test`).
The normalized induction $i_P^H\sigma$ (`Cut.induce`) acts on $H$.
`Cut.inducedTrace` evaluates its character at $f_H$ using the pullback $dh$
of the Haar measure of $L.X$.
The cut's Iwasawa identity expresses $dh$ as the pushforward of
$dm\,du\,dk$ by $(m,u,k)\mapsto muk$.

`inductionCharacterOfOrdinary` uses this measure and the cut's Levi measure
$dm$ in `ParabolicChart.OrdinaryInductionTraceStatement`. The two chart maps
are the inclusion of $M$ in $H$, and the chart radical is the unimodular
subgroup $U$ of the semidirect decomposition. The field `C.half` identifies
the chart root with the positive half modulus of the Levi action on $U$.
Thus the Levi test is
\[
  (C.\mathrm{constant}\,f)(m)=\delta_P(m)^{1/2}
    \int_{U\times K} f_H(k^{-1}muk)\,du\,dk.
\]
Indeed, `Cut.constant` composes restriction with `constantTest` for the
trivial character. Its pointwise equality with `C.chart.constant 1` applied
to $f_H$ holds by definition. With the given admissibility proofs for
$\sigma$ and its normalized induction, the ordinary formula therefore gives
\[
  \operatorname{tr}_{dh}(i_P^H\sigma)(f_H)
  =\operatorname{tr}_{dm}(\sigma)(C.\mathrm{constant}\,f),
\]
whose right side is `Cut.leviTrace` evaluated on this Levi test.
