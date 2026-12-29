# Evaluation in the normalized induction space

`ParabolicChart.ordinaryInductionTrace` proves `OrdinaryInductionTraceStatement`
for `Aubert.General.normalizedInductionFunctor`. It applies
`ordinaryInductionTrace_of_inductionTrace` to the general formula
`ParabolicChart.inductionTrace` in `InductionKernel`. Both group types have
universe $u$, the inducing space has universe $v$, and the smooth section
space has universe $\max(u,v)$.

The character `closedHalfCharacter` on the parabolic is the pullback of its
restriction to the Levi by `closedHalfCharacter_eq_comp_projection`, using
triviality of the inner modulus of the radical. The assumed formula for the
chart root identifies this restriction with the normalizing factor. In
particular the root is multiplicative.

Evaluation realizes smooth induction as a full `InducedModel` with the
identity twist. Its covariance follows from the projection of $mu$ to $m$.
Conversely, to construct a smooth section from a function with this covariance
and a uniform open right stabilizer, write any $p$ as $m(m^{-1}p)$, where $m$
is its Levi projection. This gives covariance under the whole parabolic and
allows the use of `Induction.smoothFunctionOf`. The chart trace formula then
applies, and `twistedDistribution_one` identifies both traces with ordinary
distributions.

Thus, with $\pi$ the normalized induction of $\sigma$, the equality is
$$
  \operatorname{tr}_{dg}\pi(f)=\operatorname{tr}_{dm}\sigma(\varphi),
  \qquad \varphi(m)=r(m)\int_{U\times K} f(k^{-1}muk)\,du\,dk.
$$
Here $r$ is the chart root and the product measure $dm\,du\,dk$ pushes
forward to $dg$ by the Iwasawa hypothesis. The proof uses admissibility of
both representations. It applies to any Schwartz–Bruhat test $\varphi$ on
the Levi with these values.
