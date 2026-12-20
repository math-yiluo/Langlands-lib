# Proof of the identity specialization of normalized Weyl operators

The theorem `normalizedIdentity : NormalizedIdentityStatement.{u, v}` proves the
statement of module
`Langlands.Endoscopy.GenericIntertwining.NormalizedIdentityStatement`.

## Proof

1. With `x.rep = 1`, the subgroups of `x.pullback`, the conjugates of `D.P`
   and `D.N` by \(1^{-1}\), are `D.P` and `D.N` (`ext` and `simp` with the
   definition of `Lift.pullback`).
2. For any `Q : LeviParabolic D.M` with `Q.P = D.P` and `Q.N = D.N`, the value
   of \(R_{Q|D}f\) at `g` is \(f(g)\): destructuring `Q`, substituting the two
   equalities makes `Q` the parabolic `D.toLevi` (the remaining fields are
   proofs), and the hypothesis \(R_{D|D}f=f\) applies.
3. By definition (`show`), `x.normalizedOperator π R 1 f` is
   `(x.transports_pullback.left π 1) (R D.toLevi x.pullback f)`, that is,
   \(1\cdot L(\tilde x)\) applied to \(R_{\tilde x^{-1}D\tilde x|D}f\).
   `Lift.Transports.left_eval` writes the value of
   \(1\cdot L(\tilde x)R_{\tilde x^{-1}D\tilde x|D}f\) at `g` as
   \(1\cdot(R_{\tilde x^{-1}D\tilde x|D}f)(\tilde x^{-1}g)\); `one_smul`, `x.rep = 1`,
   `inv_one` and `one_mul` reduce it to \((R_{\tilde x^{-1}D\tilde x|D}f)(g)\), and
   step 2 with step 1 finishes.

The proof uses the axioms `propext`, `Classical.choice` and `Quot.sound` only.
