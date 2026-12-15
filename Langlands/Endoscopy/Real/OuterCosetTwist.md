# Cancellation of simultaneous twists on the inverse component

`Langlands.Endoscopy.Real.outerCosetTwist` proves
[`OuterCosetTwistStatement`](OuterCosetStatement.md). Fix a component
extension \(\rho\), a representation extension \(P\), a character
\(\chi:A\to\mathbb C^\times\) and \(s\in C\). Put \(a=q(s^{-1})\).

The local equality `hop` compares the [weighted operators](OuterCoset.md)
at each \(g\in G\). Expanding both twists gives
\[
  \rho^\chi(s) P^\chi(g,a)
  = \bigl(\chi(q(s))\rho(s)\bigr)\chi(q(s^{-1})) P(g,a)
  = \rho(s) P(g,a).
\]
Lean combines the two scalar actions with `smul_smul` and writes the
product as the value of a product in \(\mathbb C^\times\). Commuting the
last two factors places the character values together. Since both \(q\)
and \(\chi\) preserve inverses, those values cancel. This works for any
component group \(A\).

Applying a complex linear functional \(L\) to `hop` and moving the
weights outside \(L\) gives `hL`. For a finite set \(t\subseteq G\) and
coefficients \(b:G\to\mathbb C\), Lean distributes \(L\) and the outer
weight over the sum on each side. In each summand it moves \(b(g)\) to
the front, applies `hL` to the weighted evaluation and then restores the
order of the factors. `Finset.sum_congr` combines these equalities.

This is the algebraic cancellation in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
Appendix E.1, p. 196, (6) and the following equivariance argument
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The inverse component agrees with Kaletha–Mezo, §6.1, (6.1.1), p. 38
(`kaletha-mezo-2605-06922-v1-pdf`, SHA-256
`30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`),
where the dual label at \(s^{-1}\) contributes \(\rho(s)\) for a character.
The proof compares given extensions under simultaneous twisting. Existence
of extensions and the analytic character identity are separate questions.
