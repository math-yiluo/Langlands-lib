# Proof of the inverse specialization of normalized Weyl operators from the instances used

The theorem `normalizedInverseOn : NormalizedInverseOnStatement.{u, v}` proves
the statement of module
`Langlands.Endoscopy.GenericIntertwining.NormalizedInverseOnStatement`.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Proposition 1.7.2 (p. 25) and §A.6 (pp. 151–154): the product relation
\(R_P(w'w,\pi_\lambda)=R_{P'}(w',w\pi_\lambda)\circ R_P(w,\pi_\lambda)\) at
\(w'=w^{-1}\), combined with \(R_P(1,\pi_\lambda)=1\). The Lean proof follows
this route: it proves the product relation and the identity specialization for
the instances of the hypotheses that the statement supplies, and composes them.

## Proof

The file contains two private lemmas.

- `inverseOn_identity_aux` is the argument of the identity specialization:
  for `x : Lift D D` with `x.rep = 1` and a family with \(R_{D|D}=1\), the
  value of `x.normalizedOperator π R 1 f` at `g` is \(f(g)\). The decomposition
  \(\tilde x^{-1}D\tilde x\) has the subgroups of `D`, so it is `D.toLevi` after
  destructuring and substitution, and `Lift.Transports.left_eval` with
  \(\tilde x=1\) removes the left translation.
- `inverseOn_product_aux` is the §A.6 computation for lifts
  `a : Lift D E`, `b : Lift E F`, `w : Lift D F` with `LiftProduct a b w`,
  from the multiplicativity instance
  \(R_{Q_3|D}=R_{Q_3|Q_2}\circ R_{Q_2|D}\) for \(Q_2=\tilde a^{-1}E\tilde a\),
  \(Q_3=\tilde w^{-1}F\tilde w\), the conjugation instance
  \(L(\tilde a)R_{Q_3|Q_2}=R'_{\tilde b^{-1}F\tilde b|E}L(\tilde a)\) and the left
  cocycle `LiftProduct.LeftCocycle`: it unfolds `Lift.normalizedOperator` and
  `Lift.Transports.normalized`, rewrites with the first and the third, and then,
  on each section, pulls the scalar \(\kappa_1\) out of the left translations,
  applies the conjugation instance, and puts \(\kappa_1\) back by linearity.

The theorem applies `inverseOn_product_aux` with `F = D` and `κ = 1`. The value
at `g` of the composite \(N(b)N(a)f\) in `I_D(b(aπ))` equals, by definition of
`LiftProduct.cast` (the identity on values), the value of
`D.map (p.cast π)` applied to it; by the product relation this is the value of
`w.normalizedOperator π R 1 f`, which `inverseOn_identity_aux` with
`w.rep = 1` identifies with \(f(g)\).

The proof uses the axioms `propext`, `Classical.choice` and `Quot.sound` only.
