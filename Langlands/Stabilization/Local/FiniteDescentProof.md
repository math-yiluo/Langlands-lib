# Proof of regular finite-place descent

`Langlands.Stabilization.Local.FiniteDescent.finiteDescent` proves
`Langlands.Stabilization.Local.FiniteDescent.Statement`. The calculation
starts at the terms of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, X.7.2, pp. 1228–1229, (2). It evaluates
the strongly regular rows at finite places under `Realized S`.
The derivation of the splitting formula lies outside this calculation.
The source is `moeglin-waldspurger-2016-twisted-stabilization-2`,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

## Vanishing and evaluation

`eliminate` uses the two distinct places of relative cuspidality
supplied by `Applicable S f`. At most one is the distinguished
place in each term. If both local Levi subspaces miss the required
conjugates, a place distinct from the distinguished one has zero
constant term and hence zero ordinary orbital value. The product
vanishes. In the second case of `Row.discarded`,
`agreed` uses `PadicKey.Agrees` at the distinguished place to make
the difference zero. The rows already specify strongly regular points,
so this calculation needs no further use of the support witness.

For a class of the selected Levi, `evaluate` writes the orbital value
of a pure tensor as a product. In `selected` each factor away from the
distinguished place \(i\) is the image of a compact constant term.
`OrbitalChart.eval_ofCompact` preserves its orbital value because
cutting a representative at the height of the orbit multiplies its
value by one. At \(i\) the first clause of `Epsilon.Realizes` gives
\(I^{\mathcal E}-I\) for the orbital value of epsilon, as in X.3.5,
p. 1164. Formula (2) uses \(I-I^{\mathcal E}\). Thus for the pure
tensor \(t\) of the tests and a class \(d\),
\[
  d.\mathrm{row}.\mathrm{term}(f,i)=-d.\mathrm{orbital}(S.h_i(t)).
\]
This accounts for the sign when identifying (2) with an evaluation
of the tensor defined on p. 1228.

`restricted` uses the assumed agreement outside \(U\) to extend the
sum over \(U\) to all of \(V\) by adding zero terms. Linearity gives
\(-d.\mathrm{orbital}(S.\mathrm{total}(t))\).

## Weyl weight

Write \(W\) for the ambient finite group of `LeviWeylOrbit` and
let \(H \le N \le W\), with Levi Weyl group \(H\) and stabilizer \(N\).
The index formula in `count` gives
\([N:H][W:N]|H|=|W|\), so \([N:H]\) is nonzero in \(\mathbb C\).
There are \([W:N]\) translates, each with the weight \(|H|/|W|\) of
VI.6.11, pp. 745–746. For a value \(-x\) constant on the orbit, `orbit` gives
\[
  \sum_{\ell\in W/N} \frac{|H|}{|W|}(-x)=-[N:H]^{-1}x.
\]
The scalar is nonzero. Distributing the sign through the finite
linear combination of orbital evaluations proves the last identity.
The theorem takes the same sum on every translate and leaves the
transport of global coefficients to the global comparison.
