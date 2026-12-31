# The auxiliary character at a rational base point

Arthur, *A stable trace formula I*, §4, (4.1)–(4.4), separates the
global pairing from the local choices of transfer factors. The change
of auxiliary embedding in §6, pp. 82–83 uses a character on the finer
group. This calculation uses the inverse character on tests as in
`AuxiliaryTwistTransport` and computes the correction needed in
`MeasuredDescent.balanced_of_relative`.

Let \(a_v,a'_v\) be the normalized values at the two base pairs and
\(p,p'\) the global pairings. Let \(c,c'\) denote the products of the
canonical values outside the admissible set \(V\).
`Reference.correction` assumes that the products of the multipliers
\(\chi_v\) over finite sets tend to \(p/p'\) and that outside \(V\)
the multiplier sends the first canonical value to the second.
Then
\[
   \prod_{v\in V} \chi_v = \frac{p c}{p' c'} .
\]
Indeed \(\chi_v a_v/a'_v=1\) off \(V\). On finite sets containing
\(V\) and the two finite supports of the normalized base factors,
the product of these ratios equals the product of the multipliers
times \(p^{-1}/(p')^{-1}\). Its limit is one. Using both finite base
product identities in the ratio on \(V\) gives the formula.

`Cocenter.baseWeight` evaluates the inverse local character at the
target point of the finer base pair. `baseWeight_tendsto` identifies
the finite product with the inverse global character of the truncated
adelic target. Localization followed by passage to the place points
recovers the actual adelic coordinates. The identity for finite products
follows by inserting one place at a time. Truncations converge to the
target, and the character is continuous and trivial on this rational
point by `Cocenter.automorphic` for the normalized Weil model.

`baseWeight_product` consequently supplies the finite correction when
the pairings agree and the canonical factors at the two base points
satisfy the indicated local comparison outside \(V\). Both hypotheses
concern those base points. No product of the multipliers at an arbitrary
varying local tuple is asserted to be one.
