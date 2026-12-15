# Independence of weighted coset evaluations under equivariant matching

`Langlands.Endoscopy.Real.outerCosetIndependence` proves
[`OuterCosetIndependenceStatement`](OuterCosetStatement.md). It compares
pairs matched by a given equivariant map \(M\) from component characters
extending \(\eta\) to semidirect product representations extending \(\pi\).

By [`componentCharacterExtension`](ComponentCharacterExtensionProof.md),
there exists a component extension. Its image under \(M\) gives an
extension of \(\pi\). The same theorem supplies, for any two labels
\(\rho,\sigma\), a unique character \(\chi\) of \(A\) such that
\(\rho^\chi=\sigma\). Equivariance gives
\[
  M(\rho)^\chi = M(\rho^\chi) = M(\sigma).
\]
Any character satisfying both equalities of twists must already carry
\(\rho\) to \(\sigma\), so uniqueness for the labels gives uniqueness for
the matched pairs.

For each \(s\in C\), [`outerCosetTwist`](OuterCosetTwist.md) compares
\((\rho,M(\rho))\) with its simultaneous twist by \(\chi\). The weight
and the operator on the component \(q(s^{-1})\) acquire reciprocal
factors \(\chi(q(s))\) and \(\chi(q(s^{-1}))\). Rewriting the twisted
pair as \((\sigma,M(\sigma))\) gives all of
[`SameCosetEvaluations`](OuterCoset.md), including equality of weighted
operators and of linear evaluations on single terms and finite sums.

This is the algebraic comparison behind (5) and (6) following (ECR) in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1, pp. 196–197
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The comparison covers the image of \(M\) and needs no surjectivity of
\(M\). Constructing the packet correspondence and proving the distribution
identity are separate questions.
