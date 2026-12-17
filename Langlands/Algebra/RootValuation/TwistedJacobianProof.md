# The Jacobian order on a twisted Cartan stratum

`Langlands.RootValuation.twistedJacobian` proves
[`TwistedJacobianStatement`](TwistedJacobian.md). Write $t=u^\ell$ and let
$y=E.\mathrm{expand}(x)$ be the vector series in $u$. The two terms in
the formula come from the split Jacobian at $y$ and the change to the
twisted basis.

## The split determinant

For a linear form $a$, `coeff_eval_formPolynomial` computes the coefficient
of $u^r$ after evaluating `formPolynomial B a` on `seriesCoordinates B y`.
It is
\[
  \sum_j a(B_j)\,(B.\mathrm{repr}(y_r))_j = a(y_r),
\]
by linearity and reconstruction from the basis. For $a=\alpha_i$ the
stratum condition gives a nonzero coefficient at $m_i$ and zero coefficients
below it. Thus `PowerSeries.order_eq_nat` gives order $m_i$.

Let $J$ be the evaluation of $\det (df)$ on the same coordinates.
`split_order` applies the evaluation ring homomorphism to the assumed
polynomial identity for the square of the determinant. The constant unit
remains a unit and so has order zero. Additivity of order on products and
`PowerSeries.order_pow` give
\[
  2\operatorname{ord}_u J = \sum_i m_i.
\]

## The change of basis

The order identity in [`twistedChainRule`](TwistedChainRuleProof.md) gives
\[
  \ell\operatorname{ord}_t\det(dg)_x = \operatorname{ord}_u J + \sum_j s_j,
\]
where $s_j$ are the shifts of $E$. For the given integral matrix with
$M^\ell=1$ realizing $w$ in $B$, [`twistedIndex`](TwistedIndexProof.md)
gives $2\sum_j s_j=\ell\,\mathrm{conductor}(w)$. Doubling the chain rule
and substituting both identities proves
\[
  2\ell\operatorname{ord}_t\det(dg)_x = \sum_i m_i + \ell\,\mathrm{conductor}(w).
\]
All order calculations take place in the extended natural numbers, so no
separate nonvanishing assumption on the twisted determinant is needed.

## Relation to the root valuation formula

Goresky, Kottwitz and MacPherson, *Codimensions of root valuation strata*,
Lemma 8.2.1, p. 18, separate the two contributions in (8.2.1) and (8.2.2).
In their setting $m_i=\ell r(\alpha_i)$ and $\sum_i m_i=\ell\delta_r$
by the definition of $\delta_r$ on p. 17. Their (2.3.1), p. 4, uses the
product over positive roots. Squaring it and absorbing the signs of the
negative roots into the unit gives the split identity used here. The Lean
theorem assumes this identity for an arbitrary finite family of forms.

The cited edition is `gkm-root-valuation-strata-math-0601197v1`, arXiv
math/0601197v1, PDF SHA-256
`6510e4a518d897b1e1018bc21791b3f467ecfc9b35249103c1fd9a05892e812b`.
