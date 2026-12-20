# Proof of the inverse specialization of normalized Weyl operators

The theorem `normalizedInverse : NormalizedInverseStatement.{u, v}` proves the
statement of module
`Langlands.Endoscopy.GenericIntertwining.NormalizedInverseStatement`.

## Proof

The file contains two private lemmas.

- `inverse_identity_aux` is the argument of the identity specialization: for
  `x : Lift D D` with `x.rep = 1` and a family with \(R_{Q|Q}=1\), the value of
  `x.normalizedOperator π R 1 f` at `g` is \(f(g)\). The parabolic
  \(\tilde x^{-1}D\tilde x\) has the subgroups of `D`, so it is `D.toLevi` after
  destructuring and substitution, and `Lift.Transports.left_eval` with
  \(\tilde x=1\) removes the left translation.
- `inverse_product_aux` is the §A.6 computation for lifts
  `a : Lift D E`, `b : Lift E F`, `w : Lift D F` with `LiftProduct a b w`:
  multiplicativity gives \(R_{Q_3|D}=R_{Q_3|Q_2}\circ R_{Q_2|D}\) for
  \(Q_2=\tilde a^{-1}E\tilde a\), \(Q_3=\tilde w^{-1}F\tilde w\); the left cocycle
  hypothesis rewrites \(\kappa L(\tilde w)\); then, on each section, the scalar
  \(\kappa_1\) is pulled out of the left translations, the conjugation
  hypothesis turns \(L(\tilde a)R_{Q_3|Q_2}\) into
  \(R'_{\tilde b^{-1}F\tilde b|E}L(\tilde a)\), and linearity puts \(\kappa_1\) back.

The theorem applies `inverse_product_aux` with `F = D` and `κ = 1`. The value at
`g` of the composite \(N(b)N(a)f\) in `I_D(b(aπ))` equals, by definition of
`LiftProduct.cast` (the identity on values), the value of
`D.map (p.cast π)` applied to it; by the product relation this is the value of
`w.normalizedOperator π R 1 f`, which `inverse_identity_aux` with
`w.rep = 1` identifies with \(f(g)\).

The proof uses the axioms `propext`, `Classical.choice` and `Quot.sound` only.
