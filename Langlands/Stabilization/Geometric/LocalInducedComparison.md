# Induced arguments in the ordinary and principal comparisons

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 34 and 38–39, checks cuspidality by descent from a proper Levi $R$
of $M$. This module gives the vanishing argument in the local weighted
comparison coordinates. The two descent identities for ordinary and
endoscopic integrals, or the single stable descent identity for the
principal datum, are inputs at the distribution under consideration.

`InducedDiagram` records a source Levi chart for $R$ in $M$ and the
charts for $R$ in each $L$ and $L$ in the ambient group. It also specifies
the associated split components in a common Euclidean space. The required
inclusions include $\mathfrak a_M\subsetneq\mathfrak a_R$. The triplet
for $L$ must be earlier than the ambient triplet whenever
$\mathfrak a_G\subsetneq\mathfrak a_L$. The relationship of the specified
components with particular groups and triplets must be supplied in the
application. Constant terms are `SourceLevi.constant` using the same
`DescentLaws` throughout, and induction on distributions is their dual.

The coefficients are `descentD` and `descentE` with the Euclidean measures
and, for the latter, the given central subgroups. A nonzero ordinary
coefficient requires $\mathfrak a_M+\mathfrak a_L=\mathfrak a_R$ by
`descentD_ne_zero_iff`. This excludes $\mathfrak a_L=\mathfrak a_G$.
The stable coefficient vanishes whenever the ordinary one does. Hence
`prior_of_d` and `prior_of_e` justify the use of the strict triplet part of
the induction hypothesis in both sums.

* `induced_defect` compares the two descent sums as distributions on the
  ambient orbital quotient. Each nonzero summand uses a lower comparison
  in the specified domain. The measured equality implies equality at the
  given geometric argument of $R$ by `sourceStabilityLaws`, and the two
  summands are equal after pullback. Their difference therefore vanishes
  on every test.
* `induced_principal` assumes the given argument is stable geometric for
  the contributing lower rows. It requires the pullbacks of the common
  regular stable rows of $L$ under the ambient constant term to be stable.
  On an unstable ambient test these rows vanish, so
  `Equisingular.stable_detect` makes each relevant constant term unstable.
  The strict prior stability assertions, converted by `sourceStabilityLaws`,
  then kill these tests term by term.

These statements prove vanishing at the induced arguments to which the
specified descent data apply. They do not assert the existence of the
charts or of the weighted descent formulas for a particular global datum.
